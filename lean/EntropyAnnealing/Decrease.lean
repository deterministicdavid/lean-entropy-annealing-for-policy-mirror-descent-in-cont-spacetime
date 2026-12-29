module

public import EntropyAnnealing.Flow

/-!
# The value function decreases along the flow

* `ExitModel.hasDerivWithinAt_Vπ`: a chain rule for `(τ, Z) ↦ v^{𝛑(Z)}_τ`, in the norm of `C¹(Ō)`.
  It replaces the Hadamard derivative of Proposition 3.8.
* `ExitModel.adv τ Z`: the integrand `L^a v + f + τ ln (d𝛑(Z)/dμ)` with `v = v^{𝛑(Z)}_τ`.
* `ExitModel.IsFlow.hasDerivWithinAt_value`: the derivative of `s ↦ v^{𝛑(Z_s)}_{τ_s}(x)`
  (Theorem 2.4), and `ExitModel.IsFlow.antitoneOn_value`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EntropyAnnealing

/-- If `ψ(s) = 0`, then the product rule for `t ↦ Γ(t) ψ(t)` at `s` only needs continuity of `Γ`. -/
lemma HasDerivWithinAt.clm_apply_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Γ : ℝ → E →L[ℝ] F} {ψ : ℝ → E} {ψ' : E} {I : Set ℝ}
    {s : ℝ} (hΓ : ContinuousWithinAt Γ I s) (hψ : HasDerivWithinAt ψ ψ' I s) (h0 : ψ s = 0) :
    HasDerivWithinAt (fun t ↦ Γ t (ψ t)) (Γ s ψ') I s := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hψ ⊢
  have h1 : Tendsto Γ (𝓝[I \ {s}] s) (𝓝 (Γ s)) := hΓ.mono_left (nhdsWithin_mono _ sdiff_subset)
  refine ((isBoundedBilinearMap_apply.continuous.tendsto (Γ s, ψ')).comp
    (h1.prodMk_nhds hψ)).congr fun t ↦ ?_
  simp [slope_def_module, h0]

/-- A function of the state, as a function of state and action. -/
def Bb.lift {X : Type*} (A : Type*) [MeasurableSpace X] [MeasurableSpace A] (r : Bb X) :
    Bb (X × A) := .mk (fun y ↦ r y.1) (r.isBdd.comp measurable_fst)

@[simp] lemma Bb.lift_apply {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (r : Bb X)
    (y : X × A) : r.lift A y = r y.1 := rfl

namespace ExitModel

variable {X A J : Type*} [MeasurableSpace X] [MeasurableSpace A] [NormedAddCommGroup J]
  [NormedSpace ℝ J] (M : ExitModel X A J)

/-- The solution operators depend on `Z` in a Lipschitz way. -/
lemma norm_G_gibbs_sub_le (Z Z' : Bb (X × A)) :
    ‖M.G (gibbs M.μ Z) - M.G (gibbs M.μ Z')‖
      ≤ M.K * (20 * ‖M.ℓ‖ * M.C) * ‖Z - Z'‖ := by
  have hK := M.K_nonneg
  have hC := M.C_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  set w' := M.G (gibbs M.μ Z') h
  set e := avg (gibbs M.μ Z) (M.ℓ w') - avg (gibbs M.μ Z') (M.ℓ w')
  have h1 : M.G (gibbs M.μ Z) h - w' = M.G (gibbs M.μ Z) (Bb.toLp M.p M.ν e) := by
    refine M.eq_G _ ?_
    convert M.dom.sub_mem (M.G_spec (gibbs M.μ Z) h) (M.G_spec (gibbs M.μ Z') h) using 1
    simp only [e, w', map_sub, Prod.mk_sub_mk]
    congr 1; abel
  change ‖M.G (gibbs M.μ Z) h - w'‖ ≤ _
  rw [h1]
  refine (M.norm_G_toLp_le _ _).trans ?_
  have h2 : ‖e‖ ≤ 20 * ‖Z - Z'‖ * (‖M.ℓ‖ * (M.C * ‖h‖)) := by
    refine ((avg (gibbs M.μ Z) - avg (gibbs M.μ Z')).le_opNorm (M.ℓ w')).trans ?_
    refine mul_le_mul (norm_avg_gibbs_sub_le _ _ _) ?_ (norm_nonneg _) (by positivity)
    exact (M.ℓ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (M.norm_G_apply_le _ _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h2 hK).trans_eq (by ring)

lemma continuous_G_gibbs : Continuous fun Z ↦ M.G (gibbs M.μ Z) := by
  have hK := M.K_nonneg
  have hC := M.C_nonneg
  have h0 : 0 ≤ M.K * (20 * ‖M.ℓ‖ * M.C) := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (M.K * (20 * ‖M.ℓ‖ * M.C)))
    fun Z Z' ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ h0]
  exact M.norm_G_gibbs_sub_le Z Z'

variable {τ : ℝ → ℝ} {Z : ℝ → Bb (X × A)} {τ' s : ℝ} {Z' : Bb (X × A)} {I : Set ℝ}

/-- Differentiability of the value function along curves of temperatures and policies. -/
theorem hasDerivWithinAt_Vπ (hτ : HasDerivWithinAt τ τ' I s) (hZ : HasDerivWithinAt Z Z' I s) :
    HasDerivWithinAt (fun t ↦ M.Vπ (τ t) (Z t))
      (M.G (gibbs M.μ (Z s)) (Bb.toLp M.p M.ν
        (covCLM M.μ (Z s) Z' (M.q (M.Vπ (τ s) (Z s)) + τ s • Z s) + τ' • kl M.μ (Z s)))) I s := by
  set q := M.q (M.Vπ (τ s) (Z s))
  let φ : ℝ → Bb X := fun t ↦ avg (gibbs M.μ (Z t)) (q + τ t • Z t) - τ t • lme M.μ (Z t)
  have hφ : HasDerivWithinAt φ (covCLM M.μ (Z s) Z' (q + τ s • Z s) + τ' • kl M.μ (Z s)) I s := by
    have h1 : HasDerivWithinAt (fun t ↦ avg (gibbs M.μ (Z t))) (covCLM M.μ (Z s) Z') I s :=
      (hasFDerivAt_avg_gibbs M.μ (Z s)).comp_hasDerivWithinAt s hZ
    have h2 : HasDerivWithinAt (fun t ↦ lme M.μ (Z t)) (avg (gibbs M.μ (Z s)) Z') I s :=
      (hasFDerivAt_lme M.μ (Z s)).comp_hasDerivWithinAt s hZ
    refine ((h1.clm_apply ((hτ.smul hZ).const_add q)).sub (hτ.smul h2)).congr_deriv ?_
    simp only [kl, map_add, map_smul, smul_sub, Pi.smul_apply']; abel
  have hφ' : ∀ t, φ t = avg (gibbs M.μ (Z t)) q + τ t • kl M.μ (Z t) := fun t ↦ by
    simp only [φ, kl, map_add, map_smul, smul_sub]; abel
  have key : ∀ t, M.Vπ (τ t) (Z t)
      = M.G (gibbs M.μ (Z t)) (Bb.toLp M.p M.ν (φ t - φ s)) + M.Vπ (τ s) (Z s) := fun t ↦ by
    rw [hφ', hφ', ← sub_eq_iff_eq_add]
    exact M.V_sub_V _ _ _ _
  have h3 : HasDerivWithinAt (fun t ↦ Bb.toLp M.p M.ν (φ t - φ s))
      (Bb.toLp M.p M.ν (covCLM M.μ (Z s) Z' (q + τ s • Z s) + τ' • kl M.μ (Z s))) I s :=
    (Bb.toLp M.p M.ν).hasFDerivAt.comp_hasDerivWithinAt s (hφ.sub_const (φ s))
  have h4 : ContinuousWithinAt (fun t ↦ M.G (gibbs M.μ (Z t))) I s :=
    M.continuous_G_gibbs.continuousAt.comp_continuousWithinAt hZ.continuousWithinAt
  have h5 := (HasDerivWithinAt.clm_apply_of_eq_zero h4 h3 (by simp)).add_const (M.Vπ (τ s) (Z s))
  exact h5.congr (fun t _ ↦ key t) (key s)

/-- The integrand `L^a v + f + τ ln (d𝛑(Z)/dμ)` of Theorem 2.4, where `v = v^{𝛑(Z)}_τ`. By the
Bellman equation `½ tr(σσᵀ D²v) = -(∫ (b·Dv - c v + f) d𝛑(Z) + τ KL(𝛑(Z) | μ))` almost
everywhere, and `ln (d𝛑(Z)/dμ) = Z - lme μ Z`. -/
def adv (τ : ℝ) (Z : Bb (X × A)) : Bb (X × A) :=
  M.q (M.Vπ τ Z) + τ • (Z - (lme M.μ Z).lift A)
    - (avg (gibbs M.μ Z) (M.q (M.Vπ τ Z)) + τ • kl M.μ Z).lift A

lemma avg_lift (κ : Kernel X A) [IsMarkovKernel κ] (r : Bb X) : avg κ (r.lift A) = r :=
  Bb.ext fun x ↦ by simp [avg_apply]

lemma avg_lift_mul (κ : Kernel X A) [IsMarkovKernel κ] (r : Bb X) (w : Bb (X × A)) :
    avg κ (r.lift A * w) = r * avg κ w :=
  Bb.ext fun x ↦ by simp [avg_apply, integral_const_mul]

lemma adv_eq (τ : ℝ) (Z : Bb (X × A)) : M.adv τ Z = M.q (M.Vπ τ Z) + τ • Z
    - (avg (gibbs M.μ Z) (M.q (M.Vπ τ Z) + τ • Z)).lift A := by
  refine Bb.ext fun y ↦ ?_
  simp only [adv, kl, Bb.sub_apply, Bb.add_apply, Bb.smul_apply, Bb.lift_apply, map_add, map_smul]
  ring

/-- The covariance in the chain rule, for the direction prescribed by the flow. -/
lemma covCLM_neg_self (Z w : Bb (X × A)) : covCLM M.μ Z (-w) w
    = -avg (gibbs M.μ Z)
      ((w - (avg (gibbs M.μ Z) w).lift A) * (w - (avg (gibbs M.μ Z) w).lift A)) := by
  set m := avg (gibbs M.μ Z) w
  have h : (w - m.lift A) * (w - m.lift A)
      = w * w - m.lift A * w - m.lift A * w + m.lift A * m.lift A := by ring
  rw [covCLM_apply, h]
  simp only [map_add, map_sub, map_neg, neg_mul, avg_lift_mul, avg_lift]
  ring

variable {M}

/-- **Derivative of the value function along the flow** (Theorem 2.4):
`∂_s v = -𝔼∫Γ ∫ (L^a v + f + τ_s ln (dπ/dμ))² dπ dt + (∂_s τ_s) 𝔼∫Γ KL(π | μ) dt`. -/
theorem IsFlow.hasDerivWithinAt_value (hZ : M.IsFlow τ Z) (hs : s ∈ Ici (0 : ℝ))
    (hτ : HasDerivWithinAt τ τ' (Ici 0) s) (x : X) :
    HasDerivWithinAt (fun t ↦ M.ev (M.Vπ (τ t) (Z t)) x)
      (-M.E (gibbs M.μ (Z s)) (avg (gibbs M.μ (Z s)) (M.adv (τ s) (Z s) * M.adv (τ s) (Z s))) x
        + τ' * M.E (gibbs M.μ (Z s)) (kl M.μ (Z s)) x) (Ici 0) s := by
  have h1 := M.hasDerivWithinAt_Vπ hτ (hZ s hs)
  have h2 := ((Bb.evalCLM x).comp M.ev).hasFDerivAt.comp_hasDerivWithinAt s h1
  refine h2.congr_deriv ?_
  rw [field, covCLM_neg_self, ← adv_eq]
  change M.E _ _ x = _
  simp only [map_add, map_neg, map_smul, Bb.add_apply, Bb.neg_apply, Bb.smul_apply]

/-- If the scheduler is decreasing, then so is the value function along the flow. -/
theorem IsFlow.antitoneOn_value {τ' : ℝ → ℝ} (hZ : M.IsFlow τ Z)
    (hτ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) (hτ' : AntitoneOn τ (Ici 0))
    (x : X) : AntitoneOn (fun t ↦ M.ev (M.Vπ (τ t) (Z t)) x) (Ici 0) := by
  have hd := fun s (hs : s ∈ Ici (0 : ℝ)) ↦ hZ.hasDerivWithinAt_value hs (hτ s hs) x
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).mono interior_subset) fun s hs ↦ ?_
  have hs0 : (0 : ℝ) < s := by simpa using hs
  have h1 : τ' s ≤ 0 := by
    rw [← (hτ s hs0.le).derivWithin (uniqueDiffOn_Ici 0 s hs0.le)]
    exact hτ'.derivWithin_nonpos
  have h2 := M.E_nonneg (gibbs M.μ (Z s))
    (r := avg (gibbs M.μ (Z s)) (M.adv (τ s) (Z s) * M.adv (τ s) (Z s)))
    (fun x ↦ le_avg_of_le fun a ↦ mul_self_nonneg _) x
  have h3 := M.E_nonneg (gibbs M.μ (Z s)) (kl_nonneg M.μ (Z s)) x
  nlinarith

end ExitModel

end EntropyAnnealing
