module

public import EntropyAnnealing.Continuity
public import EntropyAnnealing.Flow

/-!
# The Hamilton–Jacobi–Bellman equation

* `ExitModel.PolicyLike N`: differences of the nonlinearity `N` are, up to `ε`, averages of
  `b·D(u - u') - c (u - u')` over a policy. This holds for all Hamiltonians in the paper.
* `ExitModel.norm_sub_le_of_policyLike`, `ExitModel.existsUnique_solves`: the a priori estimate and
  well-posedness for such nonlinearities.
* `ExitModel.Vopt τ`: the solution of the HJB equation for `τ > 0`, `ExitModel.Zopt τ`: the
  log-density of the optimal policy.
* `ExitModel.value τ κ`: the value function of an arbitrary policy, with values in `(-∞, ∞]`.
* `ExitModel.iInf_value`: verification (Proposition 2.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace EntropyAnnealing

/-! ### The soft minimum -/

section smin

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (μ : Measure A)
  [IsProbabilityMeasure μ]

/-- `smin μ τ q (x) = -τ log ∫ exp (-q(x, a) / τ) μ(da)`. -/
def smin (τ : ℝ) (q : Bb (X × A)) : Bb X := -τ • lme μ (-τ⁻¹ • q)

variable {τ : ℝ}

lemma smin_apply (τ : ℝ) (q : Bb (X × A)) (x : X) :
    smin μ τ q x = softmin τ μ fun a ↦ q (x, a) := rfl

lemma smin_eq (hτ : 0 < τ) (q : Bb (X × A)) :
    smin μ τ q = avg (gibbs μ (-τ⁻¹ • q)) q + τ • kl μ (-τ⁻¹ • q) := by
  refine Bb.ext fun x ↦ ?_
  simp only [smin, kl, map_smul, Bb.add_apply, Bb.smul_apply, Bb.sub_apply]
  field_simp; ring

/-- The excess of a Gibbs policy over the soft minimum. -/
lemma avg_add_kl_sub_smin (hτ : 0 < τ) (q Z : Bb (X × A)) :
    avg (gibbs μ Z) q + τ • kl μ Z - smin μ τ q = τ • klRel μ Z (-τ⁻¹ • q) := by
  refine Bb.ext fun x ↦ ?_
  simp only [smin, klRel, map_smul, Bb.add_apply, Bb.smul_apply, Bb.sub_apply]
  field_simp; ring

lemma smin_le (hτ : 0 < τ) (q Z : Bb (X × A)) (x : X) :
    smin μ τ q x ≤ avg (gibbs μ Z) q x + τ * kl μ Z x := by
  have h := congrArg (fun r : Bb X ↦ r x) (avg_add_kl_sub_smin μ hτ q Z)
  simp only [Bb.sub_apply, Bb.add_apply, Bb.smul_apply] at h
  have := mul_nonneg hτ.le (klRel_nonneg μ Z (-τ⁻¹ • q) x)
  linarith

lemma norm_smin_le (hτ : 0 < τ) (q : Bb (X × A)) : ‖smin μ τ q‖ ≤ ‖q‖ := by
  rw [smin, norm_smul]
  have h := norm_lme_le μ (-τ⁻¹ • q)
  rw [norm_smul, norm_neg, norm_inv] at h
  rw [norm_neg]
  have h1 : 0 < ‖τ‖ := norm_pos_iff.2 hτ.ne'
  calc ‖τ‖ * ‖lme μ (-τ⁻¹ • q)‖ ≤ ‖τ‖ * (‖τ‖⁻¹ * ‖q‖) := by gcongr
    _ = ‖q‖ := by field_simp

/-- Differences of soft minima are averages. -/
lemma exists_smin_sub_eq (hτ : 0 < τ) (q q' : Bb (X × A)) :
    ∃ (κ : Kernel X A) (_ : IsMarkovKernel κ), avg κ (q - q') = smin μ τ q - smin μ τ q' := by
  refine exists_avg_eq (κ := gibbs μ (-τ⁻¹ • q)) (κ' := gibbs μ (-τ⁻¹ • q')) (fun x ↦ ?_)
    fun x ↦ ?_
  · have h1 := smin_le μ hτ q' (-τ⁻¹ • q) x
    have h2 := congrArg (fun r : Bb X ↦ r x) (smin_eq μ hτ q)
    simp only [Bb.add_apply, Bb.smul_apply, Bb.sub_apply, map_sub] at h2 ⊢
    linarith
  · have h1 := smin_le μ hτ q (-τ⁻¹ • q') x
    have h2 := congrArg (fun r : Bb X ↦ r x) (smin_eq μ hτ q')
    simp only [Bb.add_apply, Bb.smul_apply, Bb.sub_apply, map_sub] at h2 ⊢
    linarith

end smin

namespace ExitModel

variable {X A J : Type*} [MeasurableSpace X] [MeasurableSpace A] [NormedAddCommGroup J]
  [NormedSpace ℝ J] (M : ExitModel X A J)

/-! ### Well-posedness of semilinear equations -/

/-- Differences of `N` are averages of `ℓ (u - u') = b·D(u - u') - c (u - u')`, up to `ε`. -/
def PolicyLike (N : J → Bb X) : Prop :=
  ∀ u u', ∀ ε > 0, ∃ (κ : Kernel X A) (_ : IsMarkovKernel κ),
    ‖N u - N u' - avg κ (M.ℓ (u - u'))‖ ≤ ε

variable {M} {N N' : J → Bb X}

lemma PolicyLike.norm_sub_le (hN : M.PolicyLike N) (u u' : J) :
    ‖N u - N u'‖ ≤ ‖M.ℓ‖ * ‖u - u'‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨κ, hκ, h⟩ := hN u u' ε hε
  have h1 := norm_add_le (N u - N u' - avg κ (M.ℓ (u - u'))) (avg κ (M.ℓ (u - u')))
  rw [sub_add_cancel] at h1
  have h2 := (norm_avg_apply_le κ (M.ℓ (u - u'))).trans (M.ℓ.le_opNorm _)
  linarith

/-- The a priori estimate, for solutions with the same boundary values. -/
theorem norm_sub_le_of_policyLike (hN : M.PolicyLike N) {h h' : Lp ℝ M.p M.ν} {u u' : J}
    (hu : M.Solves (h + Bb.toLp M.p M.ν (N u)) u)
    (hu' : M.Solves (h' + Bb.toLp M.p M.ν (N u')) u') : ‖u - u'‖ ≤ M.C * ‖h - h'‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK := M.K_nonneg
  obtain ⟨κ, hκ, hκ'⟩ := hN u u' (ε / (M.K + 1)) (by positivity)
  set e := N u - N u' - avg κ (M.ℓ (u - u'))
  have h1 : u - u' = M.G κ (h - h' + Bb.toLp M.p M.ν e) := by
    refine sub_eq_G_Lp κ hu hu' ?_
    simp only [e, map_sub]; abel
  rw [h1, map_add]
  refine (norm_add_le _ _).trans (add_le_add (M.norm_G_apply_le κ _) ?_)
  refine (M.norm_G_toLp_le κ e).trans ((mul_le_mul_of_nonneg_left hκ' hK).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- Stability with respect to the nonlinearity. -/
theorem norm_sub_le_of_policyLike' (hN : M.PolicyLike N) {u u' : J}
    (hu : M.Solves (Bb.toLp M.p M.ν (N u)) u) (hu' : M.Solves (Bb.toLp M.p M.ν (N' u')) u') :
    ‖u - u'‖ ≤ M.C * ‖Bb.toLp M.p M.ν (N' u' - N u')‖ := by
  have := norm_sub_le_of_policyLike hN (h := 0) (h' := Bb.toLp M.p M.ν (N' u' - N u'))
    (by rwa [zero_add]) (by rwa [← map_add, sub_add_cancel])
  rwa [zero_sub, norm_neg] at this

variable [CompleteSpace J]

/-- Existence and uniqueness for `½ tr(σσᵀ D²u) + N(u) + h = 0` in `O`, `u = g` on `∂O`. -/
theorem existsUnique_solves (hN : M.PolicyLike N) (h : Lp ℝ M.p M.ν) :
    ∃! u, M.Solves (h + Bb.toLp M.p M.ν (N u)) u := by
  have huniq : ∀ u u', M.Solves (h + Bb.toLp M.p M.ν (N u)) u →
      M.Solves (h + Bb.toLp M.p M.ν (N u')) u' → u = u' := fun u u' hu hu' ↦ by
    have := norm_sub_le_of_policyLike hN hu hu'
    rw [sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  suffices H : ∃ u, M.Solves (h + Bb.toLp M.p M.ν (N u)) u from
    let ⟨u, hu⟩ := H; ⟨u, hu, fun u' hu' ↦ huniq u' u hu' hu⟩
  -- any policy can be used at the start of the continuity path
  let κ₀ : Kernel X A := gibbs M.μ 0
  let N₀ : J → Bb X := fun u ↦ avg κ₀ (M.q u)
  have hN₀ : ∀ u u', N₀ u - N₀ u' = avg κ₀ (M.ℓ (u - u')) := fun u u' ↦ by
    simp only [N₀]; rw [← map_sub, q_sub]
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, M.PolicyLike fun u ↦ N₀ u + t • (N u - N₀ u) := by
    intro t ht u u' ε hε
    obtain ⟨κ, hκ, hκ'⟩ := hN u u' ε hε
    obtain ⟨η, hη, hη'⟩ := exists_mix κ₀ κ (θ := fun _ ↦ t) measurable_const (fun _ ↦ ht.1)
      fun _ ↦ ht.2
    refine ⟨η, hη, ?_⟩
    have h1 : N₀ u + t • (N u - N₀ u) - (N₀ u' + t • (N u' - N₀ u')) - avg η (M.ℓ (u - u'))
        = t • (N u - N u' - avg κ (M.ℓ (u - u'))) := by
      have h2 : avg η (M.ℓ (u - u'))
          = (1 - t) • avg κ₀ (M.ℓ (u - u')) + t • avg κ (M.ℓ (u - u')) := Bb.ext fun x ↦ hη' _ x
      rw [h2, ← hN₀]; module
    rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg (N u - N u' - avg κ (M.ℓ (u - u'))), ht.2]
  have key := exists_of_apriori (Γ := {y : Lp ℝ M.p M.ν × J | M.Solves y.1 y.2})
    (N₀ := fun u ↦ Bb.toLp M.p M.ν (N₀ u)) (D := fun u ↦ Bb.toLp M.p M.ν (N u - N₀ u))
    (L := ‖Bb.toLp M.p M.ν‖ * (2 * ‖M.ℓ‖)) M.C_nonneg (fun u u' ↦ ?_)
    (fun t ht h h' u u' hu hu' ↦ ?_) (fun h ↦ ⟨M.U κ₀ h, M.solves_U κ₀ h⟩) h
  · obtain ⟨u, hu⟩ := key
    exact ⟨u, by simpa only [mem_ofPred_eq, map_sub, add_sub_cancel] using hu⟩
  · rw [← map_sub]
    refine ((Bb.toLp M.p M.ν).le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : N u - N₀ u - (N u' - N₀ u') = (N u - N u') - (N₀ u - N₀ u') := by abel
    have h2 : ‖N₀ u - N₀ u'‖ ≤ ‖M.ℓ‖ * ‖u - u'‖ := by
      rw [hN₀]; exact (norm_avg_apply_le _ _).trans (M.ℓ.le_opNorm _)
    rw [h1]
    exact (norm_sub_le _ _).trans ((add_le_add (hN.norm_sub_le u u') h2).trans_eq (by ring))
  · refine norm_sub_le_of_policyLike (hpath t ht) (h := h) (h' := h') ?_ ?_
    · simpa only [mem_ofPred_eq, map_add, map_smul] using hu
    · simpa only [mem_ofPred_eq, map_add, map_smul] using hu'

/-! ### The regularised problem -/

variable (M) {τ : ℝ}

omit [CompleteSpace J] in
lemma policyLike_smin (hτ : 0 < τ) : M.PolicyLike fun u ↦ smin M.μ τ (M.q u) := by
  intro u u' ε hε
  obtain ⟨κ, hκ, h⟩ := exists_smin_sub_eq M.μ hτ (M.q u) (M.q u')
  exact ⟨κ, hκ, by rw [← q_sub, h, sub_self, norm_zero]; exact hε.le⟩

/-- The HJB equation `½ tr(σσᵀ D²v) + H_τ(·, v, Dv) = 0` in `O`, `v = g` on `∂O`. -/
def IsHJB (τ : ℝ) (v : J) : Prop := M.Solves (Bb.toLp M.p M.ν (smin M.μ τ (M.q v))) v

/-- The HJB equation has exactly one solution. -/
theorem existsUnique_isHJB (hτ : 0 < τ) : ∃! v, M.IsHJB τ v := by
  simpa only [IsHJB, zero_add] using existsUnique_solves (M.policyLike_smin hτ) 0

open Classical in
/-- The solution of the HJB equation (and `0` if `τ ≤ 0`). -/
def Vopt (τ : ℝ) : J := if hτ : 0 < τ then (M.existsUnique_isHJB hτ).choose else 0

lemma isHJB_Vopt (hτ : 0 < τ) : M.IsHJB τ (M.Vopt τ) := by
  rw [Vopt, dite_eq_left hτ]; exact (M.existsUnique_isHJB hτ).choose_spec.1

/-- `Z*_τ = -(b·Dv*_τ - c v*_τ + f) / τ`. -/
def Zopt (τ : ℝ) : Bb (X × A) := -τ⁻¹ • M.q (M.Vopt τ)

/-- The optimal policy `𝛑(Z*_τ)` attains the solution of the HJB equation. -/
theorem Vπ_Zopt (hτ : 0 < τ) : M.Vπ τ (M.Zopt τ) = M.Vopt τ := by
  refine (M.eq_V ?_).symm
  have h := M.isHJB_Vopt hτ
  rwa [IsHJB, smin_eq M.μ hτ] at h

/-- `v*_τ` is bounded in `C¹(Ō)`, uniformly in `τ > 0`. -/
theorem norm_Vopt_le (hτ : 0 < τ) : ‖M.Vopt τ‖ ≤ M.V₀ := by
  have h1 := norm_sub_le_of_policyLike (M.policyLike_smin hτ) (h := 0) (u := M.Vopt τ)
    (h' := M.g.1 - Bb.toLp M.p M.ν (smin M.μ τ (M.q M.g.2))) (u' := M.g.2)
    (by rw [zero_add]; exact M.isHJB_Vopt hτ) (by simp [Solves])
  have h2 : ‖Bb.toLp M.p M.ν (smin M.μ τ (M.q M.g.2))‖ ≤ ‖Bb.toLp M.p M.ν‖ * ‖M.q M.g.2‖ :=
    ((Bb.toLp M.p M.ν).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_smin_le M.μ hτ _) (norm_nonneg _))
  have h3 := norm_sub_le M.g.1 (Bb.toLp M.p M.ν (smin M.μ τ (M.q M.g.2)))
  have h4 := norm_le_norm_add_norm_sub' (M.Vopt τ) M.g.2
  rw [zero_sub, norm_neg] at h1
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_right h2 _)) M.C_nonneg
  unfold V₀ K
  linarith

/-! ### General policies -/

omit [CompleteSpace J]

section value

variable [MeasurableSpace.CountableOrCountablyGenerated X A] (κ : Kernel X A) [IsMarkovKernel κ]

/-- `min (KL(κ | μ), n)`. -/
def klTrunc (n : ℕ) : Bb X := .mk (fun x ↦ (min (klDiv (κ x) M.μ) n).toReal)
  ⟨((measurable_klDiv_kernel κ (Kernel.const X M.μ)).min measurable_const).ennreal_toReal, n,
    fun x ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal n.cast_nonneg (by simp)⟩

/-- `𝔼 ∫₀^τ Γ_t KL(κ | μ)(X_t) dt`, with values in `[0, ∞]`, by monotone approximation. -/
def Ekl (x : X) : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (M.E κ (M.klTrunc κ n) x)

/-- The value function `v^κ_τ(x)` of an arbitrary policy, with values in `(-∞, ∞]`. -/
def value (τ : ℝ) (x : X) : EReal :=
  (M.ev (M.V κ 0) x : EReal) + ((ENNReal.ofReal τ * M.Ekl κ x : ℝ≥0∞) : EReal)

/-- The optimal value function: the infimum over all policies. -/
def optValue (τ : ℝ) (x : X) : EReal :=
  ⨅ κ : {κ : Kernel X A // IsMarkovKernel κ}, have := κ.2; M.value κ.1 τ x

lemma value_zero (x : X) : M.value κ 0 x = M.ev (M.V κ 0) x := by simp [value]

lemma Ekl_gibbs (Z : Bb (X × A)) (x : X) :
    M.Ekl (gibbs M.μ Z) x = ENNReal.ofReal (M.E (gibbs M.μ Z) (kl M.μ Z) x) := by
  have h1 : ∀ n, ∀ y, M.klTrunc (gibbs M.μ Z) n y ≤ kl M.μ Z y := fun n y ↦ by
    rw [kl_apply]
    exact ENNReal.toReal_mono (klDiv_gibbs_ne_top _ _ _) (min_le_left _ _)
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (M.E_mono _ (h1 n) x)) ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖kl M.μ Z‖
  have h2 : M.klTrunc (gibbs M.μ Z) n = kl M.μ Z := Bb.ext fun y ↦ by
    have h3 : klDiv (gibbs M.μ Z y) M.μ ≤ n := by
      rw [← ENNReal.ofReal_toReal (klDiv_gibbs_ne_top M.μ Z y), ← kl_apply,
        ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (((kl M.μ Z).apply_le y).trans hn)
    rw [kl_apply]
    exact congrArg ENNReal.toReal (min_eq_left h3)
  exact le_iSup_of_le n (by rw [h2])

/-- For Gibbs policies the general definition agrees with `v^{𝛑(Z)}_τ`. -/
theorem value_gibbs (hτ : 0 ≤ τ) (Z : Bb (X × A)) (x : X) :
    M.value (gibbs M.μ Z) τ x = M.ev (M.Vπ τ Z) x := by
  have h := M.E_nonneg (gibbs M.μ Z) (kl_nonneg M.μ Z) x
  rw [value, Ekl_gibbs, ← ENNReal.ofReal_mul hτ, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg hτ h), ← EReal.coe_add, Vπ,
    M.ev_V_eq_add (gibbs M.μ Z) (τ • kl M.μ Z) x, map_smul]
  rfl

/-- A lower bound for the value function of an arbitrary policy: if `m ≤ ∫ q dκ + τ KL(κ | μ)`
for the bounded functions `m` and `q = q(u)`, and `u` solves the equation with `m`, then
`u ≤ v^κ_τ`. -/
theorem le_value (hτ : 0 < τ) {u : J} {m : Bb X} (hu : M.Solves (Bb.toLp M.p M.ν m) u)
    (h : ∀ x, klDiv (κ x) M.μ ≠ ∞ →
      m x ≤ avg κ (M.q u) x + τ * (klDiv (κ x) M.μ).toReal) (x : X) :
    (M.ev u x : EReal) ≤ M.value κ τ x := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((‖m‖ + ‖M.q u‖) / τ)
  rw [div_le_iff₀ hτ] at hn
  have h1 : ∀ y, 0 ≤ (avg κ (M.q u) + τ • M.klTrunc κ n - m) y := fun y ↦ by
    have h2 := (abs_le.1 ((avg κ (M.q u)).abs_apply_le y)).1
    have h3 := norm_avg_apply_le κ (M.q u)
    have h4 := m.apply_le y
    change 0 ≤ avg κ (M.q u) y + τ * (min (klDiv (κ y) M.μ) n).toReal - m y
    rcases le_total (klDiv (κ y) M.μ) n with hle | hle
    · rw [min_eq_left hle]
      linarith [h y (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hle)]
    · rw [min_eq_right hle, ENNReal.toReal_natCast]; linarith
  have h2 : M.V κ 0 - u = M.G κ (Bb.toLp M.p M.ν (avg κ (M.q u) - m)) :=
    sub_eq_G κ (M.solves_V κ 0) hu (by rw [← M.q_sub, map_sub]; abel)
  have h3 : M.ev (M.V κ 0) x - M.ev u x = M.E κ (avg κ (M.q u) - m) x := by
    rw [E_apply, ← h2, map_sub, Bb.sub_apply]
  have h4 := M.E_nonneg κ h1 x
  have h5 : avg κ (M.q u) + τ • M.klTrunc κ n - m
      = avg κ (M.q u) - m + τ • M.klTrunc κ n := by abel
  rw [h5, map_add, map_smul, Bb.add_apply, Bb.smul_apply, ← h3] at h4
  have h6 : 0 ≤ M.E κ (M.klTrunc κ n) x := M.E_nonneg κ (fun _ ↦ ENNReal.toReal_nonneg) x
  calc (M.ev u x : EReal)
      ≤ ((M.ev (M.V κ 0) x + τ * M.E κ (M.klTrunc κ n) x : ℝ) : EReal) := by
        exact_mod_cast (by linarith)
    _ = (M.ev (M.V κ 0) x : EReal)
          + ((ENNReal.ofReal τ * ENNReal.ofReal (M.E κ (M.klTrunc κ n) x) : ℝ≥0∞) : EReal) := by
        rw [← ENNReal.ofReal_mul hτ.le, EReal.coe_ennreal_ofReal,
          max_eq_left (mul_nonneg hτ.le h6), EReal.coe_add]
    _ ≤ _ := by
        refine add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
        gcongr
        exact le_iSup (fun n ↦ ENNReal.ofReal (M.E κ (M.klTrunc κ n) x)) n

variable [CompleteSpace J]

/-- No policy beats the solution of the HJB equation. -/
theorem Vopt_le_value (hτ : 0 < τ) (x : X) : (M.ev (M.Vopt τ) x : EReal) ≤ M.value κ τ x := by
  refine M.le_value κ hτ (M.isHJB_Vopt hτ) (fun y hy ↦ ?_) x
  have h := softmin_le_regObj (μ := M.μ) (m := κ y) hτ
    ((M.q (M.Vopt τ)).isBdd.section_right y).1 fun a ↦ (M.q (M.Vopt τ)).abs_apply_le _
  rw [regObj_of_ne_top hτ hy] at h
  exact EReal.coe_le_coe_iff.1 h

/-- **Verification** (Proposition 2.5): the solution of the HJB equation is the optimal value
function. The infimum is attained at `𝛑(Z*_τ)` by `Vπ_Zopt`. -/
theorem optValue_eq (hτ : 0 < τ) (x : X) : M.optValue τ x = M.ev (M.Vopt τ) x := by
  refine le_antisymm ?_ (le_iInf fun κ ↦ have := κ.2; M.Vopt_le_value κ.1 hτ x)
  refine iInf_le_of_le ⟨gibbs M.μ (M.Zopt τ), inferInstance⟩ (le_of_eq ?_)
  change M.value (gibbs M.μ (M.Zopt τ)) τ x = _
  rw [value_gibbs M hτ.le, Vπ_Zopt M hτ]

end value

end ExitModel

end EntropyAnnealing
