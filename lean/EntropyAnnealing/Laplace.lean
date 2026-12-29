module

public import EntropyAnnealing.Annealing

/-!
# Laplace asymptotics without second derivatives

* `softmin_sub_le_of_lipschitzOn`: if `K` is convex and compact in a space of dimension `k`, `μ` is
  the uniform distribution on `K` and `h` is `L`-Lipschitz on `K`, then for `τ ≤ 1/e` the soft
  minimum of `h` exceeds each value `h(a₀)`, `a₀ ∈ K`, by at most `(k + L diam K) τ ln (1/τ)`.
  It replaces Lemmas 7.1 and 7.2 of the paper. Neither uniqueness of the minimiser, nor its
  position in `K`, nor second derivatives of `h` play a role.
* `ExitModel.biasRate_of_lipschitz`: Assumption 2.12 with `α = 1`, for coefficients which are
  Lipschitz in the action uniformly in the state.
* `lipschitzOnWith_of_hessian_le`: the hypotheses of Proposition 2.14 imply a uniform Lipschitz bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Real Set TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace EntropyAnnealing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `A` convex and compact with the uniform distribution, and `h` Lipschitz on `A`, the
regularisation bias of the soft minimum is at most `(k + L diam A) τ ln(1/τ)`. The proof bounds the
integral from below by the integral over the homothetic copy `a₀ + τ (A - a₀)` of `A`, which has
volume `τᵏ |A|` and on which `h ≤ h(a₀) + L diam(A) τ`. -/
theorem softmin_sub_le_of_lipschitzOn (ν : Measure E) [ν.IsAddHaarMeasure] {A : Set E} (hA : Convex ℝ A)
    (hAc : IsCompact A) (hν : ν A ≠ 0) {h : E → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L h A)
    {a₀ : E} (ha₀ : a₀ ∈ A) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ exp (-1)) :
    -τ * log ((ν.real A)⁻¹ * ∫ a in A, exp (-h a / τ) ∂ν) - h a₀
      ≤ (finrank ℝ E + L * Metric.diam A) * (τ * log (1 / τ)) := by
  have hτ1' : τ ≤ 1 := hτ1.trans (exp_le_one_iff.2 (by norm_num))
  have hlog : 1 ≤ log (1 / τ) := by
    rw [one_div, log_inv]; have := (log_le_iff_le_exp hτ).2 hτ1; linarith
  have hAfin : ν A ≠ ∞ := hAc.measure_lt_top.ne
  have hA0 : 0 < ν.real A := ENNReal.toReal_pos hν hAfin
  set D := Metric.diam A
  have hD : 0 ≤ D := Metric.diam_nonneg
  set S := AffineMap.homothety a₀ τ '' A with hS
  have hSA : S ⊆ A := by
    rintro _ ⟨a, ha, rfl⟩
    rw [AffineMap.homothety_eq_lineMap]
    exact hA.lineMap_mem ha₀ ha ⟨hτ.le, hτ1'⟩
  have hSm : MeasurableSet S :=
    (hAc.image (AffineMap.homothety a₀ τ).continuous_of_finiteDimensional).measurableSet
  have hSν : ν.real S = τ ^ finrank ℝ E * ν.real A := by
    rw [hS, measureReal_def, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity), measureReal_def]
  have hcont : ContinuousOn (fun a ↦ exp (-h a / τ)) A :=
    (hL.continuousOn.neg.div_const τ).rexp
  have hint : IntegrableOn (fun a ↦ exp (-h a / τ)) A ν := hcont.integrableOn_compact hAc
  have hb : ∀ a ∈ S, exp (-(h a₀ + L * D * τ) / τ) ≤ exp (-h a / τ) := by
    rintro _ ⟨a, ha, rfl⟩
    refine exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) hτ.le)
    have h1 := hL.dist_le_mul _ (hSA ⟨a, ha, rfl⟩) _ ha₀
    rw [dist_homothety_center, Real.norm_of_nonneg hτ.le, Real.dist_eq] at h1
    have h2 : dist a₀ a ≤ D := Metric.dist_le_diam_of_mem hAc.isBounded ha₀ ha
    have h3 : (L : ℝ) * (τ * dist a₀ a) ≤ L * D * τ := by
      have : τ * dist a₀ a ≤ τ * D := mul_le_mul_of_nonneg_left h2 hτ.le
      nlinarith [L.2, mul_le_mul_of_nonneg_left this L.2]
    linarith [le_abs_self (h (AffineMap.homothety a₀ τ a) - h a₀)]
  have hlow : τ ^ finrank ℝ E * exp (-(h a₀ + L * D * τ) / τ)
      ≤ (ν.real A)⁻¹ * ∫ a in A, exp (-h a / τ) ∂ν := by
    have h1 : exp (-(h a₀ + L * D * τ) / τ) * ν.real S ≤ ∫ a in S, exp (-h a / τ) ∂ν :=
      setIntegral_ge_of_const_le_real hSm (measure_ne_top_of_subset hSA hAfin) hb
        (hint.mono_set hSA)
    have h2 : ∫ a in S, exp (-h a / τ) ∂ν ≤ ∫ a in A, exp (-h a / τ) ∂ν :=
      setIntegral_mono_set hint (.of_forall fun _ ↦ (exp_pos _).le) (Filter.Eventually.of_forall hSA)
    rw [hSν] at h1
    rw [le_inv_mul_iff₀ hA0]
    calc _ = exp (-(h a₀ + L * D * τ) / τ) * (τ ^ finrank ℝ E * ν.real A) := by ring
      _ ≤ _ := h1.trans h2
  have hlog2 := log_le_log (by positivity) hlow
  rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp] at hlog2
  have h4 := mul_le_mul_of_nonneg_left hlog2 hτ.le
  have h5 : τ * (-(h a₀ + L * D * τ) / τ) = -(h a₀ + L * D * τ) := by field_simp
  rw [mul_add, h5] at h4
  have h6 : log (1 / τ) = -log τ := by rw [one_div, log_inv]
  have h7 : L * D * τ ≤ L * D * (τ * log (1 / τ)) := by
    have : 0 ≤ (L : ℝ) * D * τ := by positivity
    nlinarith
  rw [h6] at h7 ⊢
  nlinarith

/-- The same for the soft minimum with respect to the uniform distribution on the subtype `K`. -/
theorem softmin_le_of_lipschitzWith (ν : Measure E) [ν.IsAddHaarMeasure] {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hν : ν K ≠ 0) {μ : Measure K}
    (hμ : μ.map Subtype.val = ν[|K]) {q : K → ℝ} {L : ℝ≥0} (hL : LipschitzWith L q) (a₀ : K)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ exp (-1)) :
    softmin τ μ q ≤ q a₀ + (finrank ℝ E + L * Metric.diam K) * (τ * log (1 / τ)) := by
  classical
  let h : E → ℝ := fun x ↦ if hx : x ∈ K then q ⟨x, hx⟩ else 0
  have hq : ∀ a : K, h a = q a := fun a ↦ by simp [h]
  have hLh : LipschitzOnWith L h K := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have := hL.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
    rwa [← hq, ← hq] at this
  have h1 := softmin_sub_le_of_lipschitzOn ν hK hKc hν hLh a₀.2 hτ hτ1
  have h2 : ∫ a, exp (-τ⁻¹ * q a) ∂μ = (ν.real K)⁻¹ * ∫ a in K, exp (-h a / τ) ∂ν := by
    have h3 : ∫ a, exp (-τ⁻¹ * q a) ∂μ = ∫ x, exp (-h x / τ) ∂(μ.map Subtype.val) := by
      rw [(MeasurableEmbedding.subtypeVal hKc.measurableSet).integral_map]
      refine integral_congr_ae (.of_forall fun a ↦ ?_)
      simp only [hq]; congr 1; ring
    rw [h3, hμ, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  rw [hq, ← h2] at h1
  rw [softmin]; linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function on a convex set with a critical point and second derivative bounded by `B` is
Lipschitz with constant `B diam K`. -/
theorem lipschitzOnWith_of_hessian_le {K : Set E} (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    {h : E → ℝ} {h' : E → E →L[ℝ] ℝ} {h'' : E → E →L[ℝ] E →L[ℝ] ℝ} {B : ℝ≥0}
    (h1 : ∀ a ∈ K, HasFDerivWithinAt h (h' a) K a)
    (h2 : ∀ a ∈ K, HasFDerivWithinAt h' (h'' a) K a) (hB : ∀ a ∈ K, ‖h'' a‖₊ ≤ B)
    {a₀ : E} (ha₀ : a₀ ∈ K) (h0 : h' a₀ = 0) :
    LipschitzOnWith (B * Real.toNNReal (Metric.diam K)) h K := by
  have h3 : LipschitzOnWith B h' K := hK.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le h2 hB
  refine hK.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le h1 fun a ha ↦ ?_
  have h4 := h3.dist_le_mul a ha a₀ ha₀
  rw [h0, dist_zero_right] at h4
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ Metric.diam_nonneg]
  exact h4.trans (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hKb ha ha₀) B.2)

namespace ExitModel

/-- **Assumption 2.12 for convex action sets** (Propositions 2.14 and 2.15). If `A` is a convex
compact set with nonempty interior and the uniform distribution, and if the integrand of the
unregularised Hamiltonian is Lipschitz in the action along `v*_0`, uniformly in the state, then
`H_τ - H ≤ C τ ln (1/τ)`. -/
theorem biasRate_of_lipschitz {X J : Type*} [MeasurableSpace X] [NormedAddCommGroup J]
    [NormedSpace ℝ J] [CompleteSpace J] (ν : Measure E) [ν.IsAddHaarMeasure] {K : Set E}
    [Nonempty K] (hK : Convex ℝ K) (hKc : IsCompact K) (hν : ν K ≠ 0) {M : ExitModel X K J}
    (hμ : M.μ.map Subtype.val = ν[|K]) {L : ℝ≥0}
    (hL : ∀ x, LipschitzWith L fun a ↦ M.q M.Vopt₀ (x, a)) : M.BiasRate 1 := by
  refine ⟨finrank ℝ E + L * Metric.diam K, add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg L.2 Metric.diam_nonneg), exp (-1), ⟨exp_pos _, by simp⟩, fun τ hτ x ↦ ?_⟩
  rw [rpow_one, bias, Bb.sub_apply, smin_apply, sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine le_ciInf fun n ↦ ?_
  have := softmin_le_of_lipschitzWith ν hK hKc hν hμ (hL x) (denseSeq K n) hτ.1 hτ.2
  linarith

end ExitModel

end EntropyAnnealing
