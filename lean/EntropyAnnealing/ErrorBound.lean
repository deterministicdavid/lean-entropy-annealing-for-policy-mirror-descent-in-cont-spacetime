module

public import EntropyAnnealing.Decrease
public import EntropyAnnealing.HJB

/-!
# Error bounds for a fixed regularised problem

* `weight τ s = ∫₀ˢ exp (∫₀ʳ τ) dr`, `excess τ θ s = ∫₀ˢ (τ_r - θ)⁺ exp (∫₀ʳ τ) dr`.
* `ExitModel.IsFlow.value_sub_le`: Proposition 2.6.
* `ExitModel.IsFlow.exists_bound`, `ExitModel.IsFlow.exists_bound_of_atoms`: Theorem 2.7, for
  general and for finite action spaces.
* `ExitModel.IsFlow.value_sub_le_const`: Corollary 2.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open Real (exp log)
open scoped ENNReal NNReal

noncomputable section

namespace EntropyAnnealing

/-! ### Integrals over `[0, s]` -/

lemma continuous_extend {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) : Continuous fun r ↦ f (max r 0) :=
  hf.comp_continuous (by fun_prop) fun r ↦ le_max_right r 0

lemma integral_extend {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..t, f r = ∫ r in (0 : ℝ)..t, f (max r 0) :=
  intervalIntegral.integral_congr fun r hr ↦ by
    rw [uIcc_of_le ht] at hr; simp [max_eq_left hr.1]

lemma hasDerivWithinAt_integral {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t ↦ ∫ r in (0 : ℝ)..t, f r) (f t) (Ici 0) t := by
  have h := ((continuous_extend hf).integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
    (s := Ici 0)
  simp only [max_eq_left ht] at h
  exact h.congr (fun s hs ↦ integral_extend hs) (integral_extend ht)

/-- The integrating factor `exp (∫₀ˢ τ)`. -/
def intFactor (τ : ℝ → ℝ) (s : ℝ) : ℝ := exp (∫ r in (0 : ℝ)..s, τ r)

/-- `∫₀ˢ exp (∫₀ʳ τ) dr` -/
def weight (τ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, intFactor τ r

/-- `∫₀ˢ (τ_r - θ)⁺ exp (∫₀ʳ τ) dr` -/
def excess (τ : ℝ → ℝ) (θ s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, max (τ r - θ) 0 * intFactor τ r

section weight

variable {τ : ℝ → ℝ} {s t θ : ℝ}

lemma intFactor_pos (τ : ℝ → ℝ) (s : ℝ) : 0 < intFactor τ s := Real.exp_pos _

lemma hasDerivWithinAt_intFactor (hτ : ContinuousOn τ (Ici 0)) (ht : 0 ≤ t) :
    HasDerivWithinAt (intFactor τ) (intFactor τ t * τ t) (Ici 0) t :=
  (hasDerivWithinAt_integral hτ ht).exp

lemma continuousOn_intFactor (hτ : ContinuousOn τ (Ici 0)) : ContinuousOn (intFactor τ) (Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_intFactor hτ ht).continuousWithinAt

lemma continuousOn_excess_aux (hτ : ContinuousOn τ (Ici 0)) :
    ContinuousOn (fun r ↦ max (τ r - θ) 0 * intFactor τ r) (Ici 0) :=
  ((hτ.sub continuousOn_const).sup continuousOn_const).mul (continuousOn_intFactor hτ)

lemma weight_pos (hτ : ContinuousOn τ (Ici 0)) (hs : 0 < s) : 0 < weight τ s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuousOn_intFactor hτ).mono (by rw [uIcc_of_le hs.le]; exact Icc_subset_Ici_self)
      |>.intervalIntegrable) (fun _ _ ↦ intFactor_pos τ _) hs

lemma excess_nonneg (hs : 0 ≤ s) : 0 ≤ excess τ θ s :=
  intervalIntegral.integral_nonneg hs fun _ _ ↦
    mul_nonneg (le_max_right _ _) (intFactor_pos τ _).le

end weight

/-! ### Bounds for the entropy of Gibbs policies -/

/-- If `μ` is purely atomic with masses at least `m`, then `KL(𝛑(Z) | μ) ≤ log (1 / m)`. -/
lemma kl_le_of_atoms {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m)
    (h : ∀ᵐ a ∂μ, m ≤ μ.real {a}) (Z : Bb (X × A)) (x : X) : kl μ Z x ≤ log (1 / m) := by
  have hZ := integral_exp_pos_of_bdd (μ := μ) (Z.isBdd.section_right x).1
    fun a ↦ Z.abs_apply_le (x, a)
  have h1 : ∀ᵐ a ∂μ, Z (x, a) ≤ lme μ Z x + log (1 / m) := by
    filter_upwards [h] with a ha
    have h2 : exp (Z (x, a)) * m ≤ ∫ a, exp (Z (x, a)) ∂μ :=
      calc exp (Z (x, a)) * m ≤ exp (Z (x, a)) * μ.real {a} := by gcongr
        _ = ∫ a in {a}, exp (Z (x, a)) ∂μ := by rw [integral_singleton, smul_eq_mul, mul_comm]
        _ ≤ _ := setIntegral_le_integral (integrable_exp_section Z x μ)
            (.of_forall fun _ ↦ (Real.exp_pos _).le)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp] at h3
    rw [one_div, Real.log_inv, lme_apply]
    linarith
  have h2 : avg (gibbs μ Z) Z x ≤ lme μ Z x + log (1 / m) := by
    have h3 : ∀ᵐ a ∂gibbs μ Z x, Z (x, a) ≤ lme μ Z x + log (1 / m) :=
      (tilted_absolutelyContinuous μ _).ae_le h1
    simpa [avg_apply] using integral_mono_ae (μ := gibbs μ Z x)
      ((Z.isBdd.section_right x).integrable _) (integrable_const _) h3
  rw [kl, Bb.sub_apply]; linarith

/-- For finite `A` the hypothesis of `kl_le_of_atoms` holds for every probability measure. -/
lemma exists_atoms_of_finite {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite A] (μ : Measure A) [IsProbabilityMeasure μ] :
    ∃ m > 0, m ≤ 1 ∧ ∀ᵐ a ∂μ, m ≤ μ.real {a} := by
  classical
  have := Fintype.ofFinite A
  let s := Finset.univ.filter fun a ↦ μ.real {a} ≠ 0
  have hae : ∀ᵐ a ∂μ, a ∈ s := by
    rw [ae_iff_of_countable]
    intro a ha
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ENNReal.toReal_pos ha (measure_ne_top _ _)).ne'
  obtain ⟨a₀, ha₀⟩ := hae.exists
  obtain ⟨b, hb, hmin⟩ := s.exists_min_image (fun a ↦ μ.real {a}) ⟨a₀, ha₀⟩
  refine ⟨μ.real {b}, ?_, measureReal_le_one, hae.mono fun a ha ↦ hmin a ha⟩
  exact lt_of_le_of_ne measureReal_nonneg (Finset.mem_filter.1 hb).2.symm

namespace ExitModel

variable {X A J : Type*} [MeasurableSpace X] [MeasurableSpace A] [NormedAddCommGroup J]
  [NormedSpace ℝ J] {M : ExitModel X A J} {τ τ' : ℝ → ℝ} {Z : ℝ → Bb (X × A)} {θ s : ℝ}

section

variable (M) [CompleteSpace J]

lemma ev_Vopt_le (hθ : 0 < θ) (Z : Bb (X × A)) (x : X) :
    M.ev (M.Vopt θ) x ≤ M.ev (M.Vπ θ Z) x := by
  have h : M.Vπ θ Z - M.Vopt θ = M.G (gibbs M.μ Z)
      (Bb.toLp M.p M.ν (θ • klRel M.μ Z (-θ⁻¹ • M.q (M.Vopt θ)))) := by
    refine sub_eq_G _ (M.solves_V _ _) (M.isHJB_Vopt hθ) ?_
    rw [← avg_add_kl_sub_smin M.μ hθ, ← M.q_sub, map_sub]; simp only [Vπ]; abel
  have h1 := M.E_nonneg (gibbs M.μ Z) (r := θ • klRel M.μ Z (-θ⁻¹ • M.q (M.Vopt θ)))
    (fun y ↦ mul_nonneg hθ.le (klRel_nonneg M.μ _ _ y)) x
  rw [E_apply, ← h, map_sub, Bb.sub_apply] at h1
  linarith

lemma norm_Zopt_le (hθ : 0 < θ) : ‖M.Zopt θ‖ ≤ (‖M.ℓ‖ * M.V₀ + ‖M.f‖) / θ := by
  rw [Zopt, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hθ.le, inv_mul_eq_div]
  have := M.norm_Vopt_le hθ
  have := M.norm_q_le (M.Vopt θ)
  gcongr
  exact this.trans (by gcongr)

end

/-- The derivative of the Lyapunov function `s ↦ 𝔼∫Γ KL(𝛑(Y) | 𝛑(Z_s))(X_t) dt`, the
expectation being under the policy `𝛑(Y)`. -/
lemma IsFlow.hasDerivWithinAt_klRel (hZ : M.IsFlow τ Z) (hs : 0 ≤ s) (θ : ℝ) (Y : Bb (X × A))
    (x : X) :
    HasDerivWithinAt (fun t ↦ M.E (gibbs M.μ Y) (klRel M.μ Y (Z t)) x)
      (M.ev (M.Vπ θ Y) x - M.ev (M.Vπ (τ s) (Z s)) x + (τ s - θ) * M.E (gibbs M.μ Y) (kl M.μ Y) x
        - τ s * M.E (gibbs M.μ Y) (klRel M.μ Y (Z s)) x) (Ici 0) s := by
  set q := M.q (M.Vπ (τ s) (Z s)) with hq
  have h1 : HasDerivWithinAt (fun t ↦ klRel M.μ Y (Z t))
      (-avg (gibbs M.μ Y) (M.field τ s (Z s)) + avg (gibbs M.μ (Z s)) (M.field τ s (Z s)))
      (Ici 0) s := by
    refine ((((avg (gibbs M.μ Y)).hasFDerivAt.comp_hasDerivWithinAt s (hZ s hs)).const_sub
      (kl M.μ Y)).add ((hasFDerivAt_lme M.μ (Z s)).comp_hasDerivWithinAt s (hZ s hs))).congr_deriv ?_
    rfl
  have h2 := ((Bb.evalCLM x).comp (M.E (gibbs M.μ Y))).hasFDerivAt.comp_hasDerivWithinAt s h1
  refine h2.congr_deriv ?_
  have h3 : -avg (gibbs M.μ Y) (M.field τ s (Z s)) + avg (gibbs M.μ (Z s)) (M.field τ s (Z s))
      = (avg (gibbs M.μ Y) q + θ • kl M.μ Y - (avg (gibbs M.μ (Z s)) q + τ s • kl M.μ (Z s)))
        + (τ s - θ) • kl M.μ Y - τ s • klRel M.μ Y (Z s) := by
    simp only [field, klRel, kl, map_neg, map_add, map_smul, ← hq]; module
  have h4 := M.ev_V_sub_V (gibbs M.μ Y) (gibbs M.μ (Z s)) (θ • kl M.μ Y) (τ s • kl M.μ (Z s)) x
  rw [h3]
  change M.E (gibbs M.μ Y) _ x = _
  rw [map_sub, map_add, map_smul, map_smul, Bb.sub_apply, Bb.add_apply, Bb.smul_apply,
    Bb.smul_apply]
  exact congrArg₂ _ (congrArg₂ _ h4.symm rfl) rfl

/-- The comparison with an arbitrary Gibbs policy `𝛑(Y)` in place of the optimal one. -/
theorem IsFlow.weight_mul_le (hZ : M.IsFlow τ Z)
    (hτ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) (hτ' : AntitoneOn τ (Ici 0))
    (hs : 0 ≤ s) (θ : ℝ) (Y : Bb (X × A)) (x : X) :
    weight τ s * (M.ev (M.Vπ (τ s) (Z s)) x - M.ev (M.Vπ θ Y) x)
      ≤ M.E (gibbs M.μ Y) (klRel M.μ Y (Z 0)) x
        + excess τ θ s * M.E (gibbs M.μ Y) (kl M.μ Y) x := by
  have hc : ContinuousOn τ (Ici 0) := fun s hs ↦ (hτ s hs).continuousWithinAt
  set K := M.E (gibbs M.μ Y) (kl M.μ Y) x
  have hK : 0 ≤ K := M.E_nonneg _ (kl_nonneg M.μ Y) x
  let D : ℝ → ℝ := fun t ↦ M.E (gibbs M.μ Y) (klRel M.μ Y (Z t)) x
  let v : ℝ → ℝ := fun t ↦ M.ev (M.Vπ (τ t) (Z t)) x
  set V := M.ev (M.Vπ θ Y) x
  let ψ : ℝ → ℝ := fun t ↦ intFactor τ t * D t + weight τ t * (v s - V) - excess τ θ t * K
  have hψ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ψ
      (intFactor τ t * τ t * D t + intFactor τ t * (V - v t + (τ t - θ) * K - τ t * D t)
        + intFactor τ t * (v s - V) - max (τ t - θ) 0 * intFactor τ t * K) (Ici 0) t :=
    fun t ht ↦ (((hasDerivWithinAt_intFactor hc ht).mul
      (hZ.hasDerivWithinAt_klRel ht θ Y x)).add
      ((hasDerivWithinAt_integral (continuousOn_intFactor hc) ht).mul_const _)).sub
      ((hasDerivWithinAt_integral (continuousOn_excess_aux hc) ht).mul_const _)
  have hanti : AntitoneOn ψ (Icc 0 s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
      (fun t ht ↦ (hψ t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hψ t (interior_subset ht).1).mono
        (interior_subset.trans Icc_subset_Ici_self)) fun t ht ↦ ?_
    have ht' := interior_subset ht
    have h1 : v s ≤ v t := hZ.antitoneOn_value hτ hτ' x ht'.1 hs ht'.2
    have h2 := intFactor_pos τ t
    have h3 : (τ t - θ) * K ≤ max (τ t - θ) 0 * K := by gcongr; exact le_max_left _ _
    have h4 : intFactor τ t * τ t * D t + intFactor τ t * (V - v t + (τ t - θ) * K - τ t * D t)
        + intFactor τ t * (v s - V) - max (τ t - θ) 0 * intFactor τ t * K
        = intFactor τ t * ((v s - v t) + ((τ t - θ) * K - max (τ t - θ) 0 * K)) := by ring
    rw [h4]
    exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)
  have h1 := hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have h2 : ψ 0 = D 0 := by simp [ψ, intFactor, weight, excess]
  have h3 : 0 ≤ intFactor τ s * D s :=
    mul_nonneg (intFactor_pos τ s).le (M.E_nonneg _ (klRel_nonneg M.μ Y (Z s)) x)
  rw [h2] at h1
  change weight τ s * (v s - V) ≤ D 0 + _
  linarith

variable [CompleteSpace J]

/-- **Error bound** (Proposition 2.6). -/
theorem IsFlow.value_sub_le (hZ : M.IsFlow τ Z)
    (hτ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) (hτ' : AntitoneOn τ (Ici 0))
    (hs : 0 < s) (hθ : 0 < θ) (x : X) :
    M.ev (M.Vπ (τ s) (Z s)) x - M.ev (M.Vopt θ) x
      ≤ 1 / weight τ s * M.E (gibbs M.μ (M.Zopt θ)) (klRel M.μ (M.Zopt θ) (Z 0)) x
        + excess τ θ s / weight τ s * M.E (gibbs M.μ (M.Zopt θ)) (kl M.μ (M.Zopt θ)) x := by
  have hc : ContinuousOn τ (Ici 0) := fun s hs ↦ (hτ s hs).continuousWithinAt
  have h1 := hZ.weight_mul_le hτ hτ' hs.le θ (M.Zopt θ) x
  rw [Vπ_Zopt M hθ] at h1
  have hW := weight_pos hc hs
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hW, mul_comm]
  exact h1

/-- The error bound in terms of a bound `k` for `KL(π*_θ | μ)`. -/
lemma IsFlow.value_sub_le_of_kl_le (hZ : M.IsFlow τ Z)
    (hτ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) (hτ' : AntitoneOn τ (Ici 0))
    (hs : 0 < s) (hθ : 0 < θ) {k : ℝ} (hk : ∀ x, kl M.μ (M.Zopt θ) x ≤ k) (x : X) :
    M.ev (M.Vπ (τ s) (Z s)) x - M.ev (M.Vopt θ) x
      ≤ M.K' * ((k + 2 * ‖Z 0‖) / weight τ s + k * (excess τ θ s / weight τ s)) := by
  have hc : ContinuousOn τ (Ici 0) := fun s hs ↦ (hτ s hs).continuousWithinAt
  have hW := weight_pos hc hs
  have hP := excess_nonneg (τ := τ) (θ := θ) hs.le
  have hk0 : 0 ≤ k := (kl_nonneg M.μ (M.Zopt θ) x).trans (hk x)
  have aux : ∀ (r : Bb X) (c : ℝ), 0 ≤ c → (∀ y, 0 ≤ r y) → (∀ y, r y ≤ c) →
      M.E (gibbs M.μ (M.Zopt θ)) r x ≤ M.K' * c := fun r c hc h0 hr ↦
    ((M.E _ r).apply_le x).trans ((M.norm_E_le _ r).trans (mul_le_mul_of_nonneg_left
      (Bb.norm_le hc fun y ↦ by rw [abs_of_nonneg (h0 y)]; exact hr y) M.K'_nonneg))
  have h1 := aux _ _ (by positivity) (klRel_nonneg M.μ (M.Zopt θ) (Z 0)) fun y ↦
    (klRel_le M.μ _ (Z 0) y).trans (add_le_add_left (hk y) _)
  have h2 := aux _ _ hk0 (kl_nonneg M.μ (M.Zopt θ)) hk
  refine (hZ.value_sub_le hτ hτ' hs hθ x).trans ?_
  have h3 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hW.le)
  have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg hP hW.le)
  exact (add_le_add h3 h4).trans_eq (by ring)

variable (M)

/-- **Explicit error bound for general action spaces** (Theorem 2.7). The constant depends on the
initial condition, but not on the scheduler, the target temperature `θ`, the time or the point. -/
theorem exists_bound (Z₀ : Bb (X × A)) : ∃ C > 0, ∀ (τ τ' : ℝ → ℝ) (Z : ℝ → Bb (X × A)),
    (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) → AntitoneOn τ (Ici 0) →
    Z 0 = Z₀ → M.IsFlow τ Z → ∀ s > 0, ∀ θ > 0, ∀ x,
      M.ev (M.Vπ (τ s) (Z s)) x - M.ev (M.Vopt θ) x
        ≤ C / θ * ((1 + θ) / weight τ s + excess τ θ s / weight τ s) := by
  set Q := ‖M.ℓ‖ * M.V₀ + ‖M.f‖
  have hK := M.K'_nonneg
  have hV := M.V₀_nonneg
  have hQ : 0 ≤ Q := by positivity
  refine ⟨2 * M.K' * (Q + ‖Z₀‖) + 1, by positivity, ?_⟩
  rintro τ τ' Z hτ hτ' rfl hZ s hs θ hθ x
  have hc : ContinuousOn τ (Ici 0) := fun s hs ↦ (hτ s hs).continuousWithinAt
  have hW := weight_pos hc hs
  have hP := excess_nonneg (τ := τ) (θ := θ) hs.le
  have hk : ∀ x, kl M.μ (M.Zopt θ) x ≤ 2 * (Q / θ) := fun y ↦
    ((kl M.μ _).apply_le y).trans ((norm_kl_le M.μ _).trans
      (mul_le_mul_of_nonneg_left (M.norm_Zopt_le hθ) zero_le_two))
  refine (hZ.value_sub_le_of_kl_le hτ hτ' hs hθ hk x).trans ?_
  have h1 : 0 ≤ 1 / weight τ s := by positivity
  have h2 : 0 ≤ excess τ θ s / weight τ s := by positivity
  have h3 : (2 * M.K' * (Q + ‖Z 0‖) + 1) / θ
        * ((1 + θ) / weight τ s + excess τ θ s / weight τ s)
      - M.K' * ((2 * (Q / θ) + 2 * ‖Z 0‖) / weight τ s
        + 2 * (Q / θ) * (excess τ θ s / weight τ s))
      = 1 / θ * ((1 + θ) * (1 / weight τ s) + excess τ θ s / weight τ s)
        + 2 * M.K' * Q * (1 / weight τ s)
        + 2 * M.K' * ‖Z 0‖ / θ * (1 / weight τ s + excess τ θ s / weight τ s) := by
    field_simp; ring
  have h4 : 0 ≤ 1 / θ * ((1 + θ) * (1 / weight τ s) + excess τ θ s / weight τ s)
        + 2 * M.K' * Q * (1 / weight τ s)
        + 2 * M.K' * ‖Z 0‖ / θ * (1 / weight τ s + excess τ θ s / weight τ s) := by positivity
  linarith

/-- **Explicit error bound for finite action spaces** (Theorem 2.7). -/
theorem exists_bound_of_finite [Finite A] [MeasurableSingletonClass A] (Z₀ : Bb (X × A)) :
    ∃ C > 0, ∀ (τ τ' : ℝ → ℝ) (Z : ℝ → Bb (X × A)),
    (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) → AntitoneOn τ (Ici 0) →
    Z 0 = Z₀ → M.IsFlow τ Z → ∀ s > 0, ∀ θ > 0, ∀ x,
      M.ev (M.Vπ (τ s) (Z s)) x - M.ev (M.Vopt θ) x
        ≤ C * (1 / weight τ s + excess τ θ s / weight τ s) := by
  obtain ⟨m, hm, hm1, hat⟩ := exists_atoms_of_finite M.μ
  set k := log (1 / m)
  have hk0 : 0 ≤ k := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
  have hK := M.K'_nonneg
  refine ⟨M.K' * (k + 2 * ‖Z₀‖) + 1, by positivity, ?_⟩
  rintro τ τ' Z hτ hτ' rfl hZ s hs θ hθ x
  have hc : ContinuousOn τ (Ici 0) := fun s hs ↦ (hτ s hs).continuousWithinAt
  have hW := weight_pos hc hs
  have hP := excess_nonneg (τ := τ) (θ := θ) hs.le
  refine (hZ.value_sub_le_of_kl_le hτ hτ' hs hθ (kl_le_of_atoms M.μ hm hat _) x).trans ?_
  have h1 : 0 ≤ 1 / weight τ s := by positivity
  have h2 : 0 ≤ excess τ θ s / weight τ s := by positivity
  have h3 : (M.K' * (k + 2 * ‖Z 0‖) + 1) * (1 / weight τ s + excess τ θ s / weight τ s)
      - M.K' * ((k + 2 * ‖Z 0‖) / weight τ s + k * (excess τ θ s / weight τ s))
      = (1 / weight τ s + excess τ θ s / weight τ s)
        + 2 * M.K' * ‖Z 0‖ * (excess τ θ s / weight τ s) := by ring
  have h4 : 0 ≤ (1 / weight τ s + excess τ θ s / weight τ s)
        + 2 * M.K' * ‖Z 0‖ * (excess τ θ s / weight τ s) := by positivity
  linarith

/-! ### Constant schedulers -/

omit [CompleteSpace J] in
lemma intFactor_const (θ s : ℝ) : intFactor (fun _ ↦ θ) s = exp (θ * s) := by
  simp [intFactor, mul_comm]

omit [CompleteSpace J] in
lemma weight_const {θ : ℝ} (hθ : θ ≠ 0) (s : ℝ) :
    weight (fun _ ↦ θ) s = (exp (θ * s) - 1) / θ := by
  simp only [weight, intFactor_const]
  rw [intervalIntegral.integral_comp_mul_left (fun r ↦ exp r) hθ, integral_exp]
  simp [div_eq_inv_mul]

omit [CompleteSpace J] in
lemma excess_const (θ s : ℝ) : excess (fun _ ↦ θ) θ s = 0 := by simp [excess]

variable {M}

/-- **Exponential convergence with a constant scheduler** (Corollary 2.8). -/
theorem IsFlow.value_sub_le_const (hθ : 0 < θ) (hZ : M.IsFlow (fun _ ↦ θ) Z) (hs : 0 < s) (x : X) :
    0 ≤ M.ev (M.Vπ θ (Z s)) x - M.ev (M.Vopt θ) x ∧
    M.ev (M.Vπ θ (Z s)) x - M.ev (M.Vopt θ) x
      ≤ θ / (exp (θ * s) - 1)
        * M.E (gibbs M.μ (M.Zopt θ)) (klRel M.μ (M.Zopt θ) (Z 0)) x := by
  refine ⟨sub_nonneg.2 (M.ev_Vopt_le hθ _ x), ?_⟩
  have h := hZ.value_sub_le (τ' := fun _ ↦ 0) (fun s _ ↦ hasDerivWithinAt_const s _ _)
    (fun _ _ _ _ _ ↦ le_rfl) hs hθ x
  rwa [weight_const hθ.ne', excess_const, zero_div, zero_mul, add_zero, one_div_div] at h

end ExitModel

end EntropyAnnealing
