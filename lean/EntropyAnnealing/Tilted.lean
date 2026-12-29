module

public import EntropyAnnealing.Gibbs

/-!
# Expansion of tilted measures

Second order expansions of `h ↦ ∫ w d(ν.tilted h)` and `h ↦ log ∫ exp h dν` at `h = 0`, with
remainders which are uniform in the probability measure `ν`.

This file is taken, up to the namespace, from the first part of `Differentiability.lean` in the
MIT-licensed project https://github.com/deterministicdavid/lean-fisher-rao-grad-flow-for-ent-reg-MDPs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace EntropyAnnealing

section Tilted

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {w h : α → ℝ}
  {W δ : ℝ}

omit [MeasurableSpace α] in
lemma abs_exp_sub_le_sq {x : α} (hδ : |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    |exp (h x) - 1 - h x| ≤ δ ^ 2 :=
  (Real.abs_exp_sub_one_sub_id_le (hδ.trans hδ1)).trans (by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2)

/-- `∫ exp h dν = 1 + ∫ h dν + O(‖h‖²)`, and a lower bound. -/
lemma integral_exp_expansion (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    1 / 3 ≤ ∫ x, exp (h x) ∂ν ∧ |∫ x, exp (h x) ∂ν - 1 - ∫ x, h x ∂ν| ≤ δ ^ 2 := by
  have ih := integrable_of_bdd (μ := ν) hh hδ
  have ie := integrable_exp_of_bdd (μ := ν) hh hδ
  constructor
  · refine le_trans (b := exp (-1)) ?_
      ((Real.exp_le_exp.2 (by linarith)).trans (integral_exp_mem_Icc hh hδ).1)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
  · have hc : ∫ _, (1 : ℝ) ∂ν = 1 := by simp
    have : ∫ x, exp (h x) ∂ν - 1 - ∫ x, h x ∂ν = ∫ x, (exp (h x) - 1 - h x) ∂ν := by
      rw [integral_sub (f := fun x ↦ exp (h x) - 1) (g := h) (ie.sub (integrable_const _)) ih,
        integral_sub (f := fun x ↦ exp (h x)) (g := fun _ ↦ (1 : ℝ)) ie (integrable_const _), hc]
    rw [this]
    exact abs_integral_le_of_bdd fun x ↦ abs_exp_sub_le_sq (hδ x) hδ1

/-- Second order expansion of `h ↦ ∫ w d(ν.tilted h)` at `0`, uniform in `ν`. -/
lemma abs_integral_tilted_sub_sub_le (hw : Measurable w) (hW : ∀ x, |w x| ≤ W) (hh : Measurable h)
    (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    |∫ x, w x ∂(ν.tilted h) - ∫ x, w x ∂ν - (∫ x, w x * h x ∂ν - (∫ x, w x ∂ν) * ∫ x, h x ∂ν)|
      ≤ 18 * W * δ ^ 2 := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW x₀)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x₀)
  have iw := integrable_of_bdd (μ := ν) hw hW
  have ih := integrable_of_bdd (μ := ν) hh hδ
  have ie := integrable_exp_of_bdd (μ := ν) hh hδ
  have bwh : ∀ x, |w x * h x| ≤ W * δ := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hW x) (hδ x) (abs_nonneg _) hW0
  have iwh := integrable_of_bdd (μ := ν) (hw.mul hh) bwh
  have hr : ∀ x, |exp (h x) - 1 - h x| ≤ δ ^ 2 := fun x ↦ abs_exp_sub_le_sq (hδ x) hδ1
  have iwe : Integrable (fun x ↦ exp (h x) * w x) ν :=
    integrable_of_bdd (C := exp δ * W) (by fun_prop) fun x ↦ by
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul (Real.exp_le_exp.2 (le_of_abs_le (hδ x))) (hW x) (abs_nonneg _)
        (Real.exp_pos _).le
  set N := ∫ x, exp (h x) ∂ν
  set m := ∫ x, w x ∂ν
  set H := ∫ x, h x ∂ν
  set a := ∫ x, w x * h x ∂ν
  obtain ⟨h3, r1⟩ : 1 / 3 ≤ N ∧ |N - 1 - H| ≤ δ ^ 2 := integral_exp_expansion hh hδ hδ1
  have e1 : ∫ x, w x ∂(ν.tilted h) = (∫ x, exp (h x) * w x ∂ν) / N := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (.of_forall fun x ↦ by simp only [smul_eq_mul]; ring)
  have r2 : |(∫ x, exp (h x) * w x ∂ν) - m - a| ≤ W * δ ^ 2 := by
    have : (∫ x, exp (h x) * w x ∂ν) - m - a = ∫ x, w x * (exp (h x) - 1 - h x) ∂ν := by
      rw [← integral_sub iwe iw, ← integral_sub (f := fun x ↦ exp (h x) * w x - w x)
        (g := fun x ↦ w x * h x) (iwe.sub iw) iwh]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [this]
    exact abs_integral_le_of_bdd fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (hW x) (hr x) (abs_nonneg _) hW0
  have bm : |m| ≤ W := abs_integral_le_of_bdd hW
  have bH : |H| ≤ δ := abs_integral_le_of_bdd hδ
  have ba : |a| ≤ W * δ := abs_integral_le_of_bdd bwh
  have hN0 : 0 < N := by linarith
  have hcov : |a - m * H| ≤ 2 * W * δ := by
    calc |a - m * H| ≤ |a| + |m| * |H| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ W * δ + W * δ := add_le_add ba (mul_le_mul bm bH (abs_nonneg _) hW0)
      _ = _ := by ring
  have hN1 : |1 - N| ≤ 2 * δ := by
    have : |1 - N| ≤ |N - 1 - H| + |H| := by
      rw [show 1 - N = -((N - 1 - H) + H) by ring, abs_neg]; exact abs_add_le _ _
    nlinarith
  rw [e1]
  have id : (∫ x, exp (h x) * w x ∂ν) / N - m - (a - m * H)
      = ((1 - N) * (a - m * H) + ((∫ x, exp (h x) * w x ∂ν) - m - a) - (N - 1 - H) * m) / N := by
    field_simp; ring
  rw [id, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  have t1 : |(1 - N) * (a - m * H)| ≤ 2 * δ * (2 * W * δ) := by
    rw [abs_mul]; exact mul_le_mul hN1 hcov (abs_nonneg _) (by positivity)
  have t2 : |(N - 1 - H) * m| ≤ δ ^ 2 * W := by
    rw [abs_mul]; exact mul_le_mul r1 bm (abs_nonneg _) (by positivity)
  have := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 r2)) t2)
  have h6 : 6 * W * δ ^ 2 ≤ 18 * W * δ ^ 2 * N := by nlinarith [mul_nonneg hW0 (sq_nonneg δ)]
  linarith

/-- First order estimate for `h ↦ ∫ w d(ν.tilted h)` at `0`. -/
lemma abs_integral_tilted_sub_le (hw : Measurable w) (hW : ∀ x, |w x| ≤ W) (hh : Measurable h)
    (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    |∫ x, w x ∂(ν.tilted h) - ∫ x, w x ∂ν| ≤ 20 * W * δ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW x₀)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x₀)
  have h1 := abs_integral_tilted_sub_sub_le (ν := ν) hw hW hh hδ hδ1
  have h2 : |∫ x, w x * h x ∂ν| ≤ W * δ := abs_integral_le_of_bdd fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hW x) (hδ x) (abs_nonneg _) hW0
  have h3 : |(∫ x, w x ∂ν) * ∫ x, h x ∂ν| ≤ W * δ := by
    rw [abs_mul]
    exact mul_le_mul (abs_integral_le_of_bdd hW) (abs_integral_le_of_bdd hδ) (abs_nonneg _) hW0
  have h4 : 18 * W * δ ^ 2 ≤ 18 * W * δ := by nlinarith [mul_nonneg hW0 hδ0]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Jensen's inequality `∫ h dν ≤ log ∫ exp h dν`. -/
lemma integral_le_log_integral_exp (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) :
    ∫ x, h x ∂ν ≤ log (∫ x, exp (h x) ∂ν) :=
  (Real.le_log_iff_exp_le (integral_exp_pos_of_bdd hh hδ)).2
    (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ Set.mem_univ _) (integrable_of_bdd hh hδ) (integrable_exp_of_bdd hh hδ))

/-- `KL(ν.tilted h | ν) = O(‖h‖²)`. -/
lemma toReal_klDiv_tilted_le_sq (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    (klDiv (ν.tilted h) ν).toReal ≤ 20 * δ ^ 2 := by
  rw [toReal_klDiv_tilted hh hδ, integral_llr_tilted hh hδ]
  have h1 := le_of_abs_le (abs_integral_tilted_sub_le (ν := ν) hh hδ hh hδ hδ1)
  have h2 := integral_le_log_integral_exp (ν := ν) hh hδ
  nlinarith

/-- `0 ≤ log ∫ exp h dν - ∫ h dν = O(‖h‖²)`. -/
lemma log_integral_exp_sub_le_sq (hh : Measurable h) (hδ : ∀ x, |h x| ≤ δ) (hδ1 : δ ≤ 1) :
    log (∫ x, exp (h x) ∂ν) - ∫ x, h x ∂ν ≤ 20 * δ ^ 2 := by
  have h0 : 0 ≤ (klDiv (ν.tilted h) ν).toReal := ENNReal.toReal_nonneg
  rw [toReal_klDiv_tilted hh hδ, integral_llr_tilted hh hδ] at h0
  have h1 := le_of_abs_le (abs_integral_tilted_sub_le (ν := ν) hh hδ hh hδ hδ1)
  nlinarith

end Tilted

/-- A quadratic remainder gives Fréchet differentiability. -/
lemma hasFDerivAt_of_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {φ' : E →L[ℝ] F} {x : E} {C : ℝ}
    (h : ∀ v, ‖v‖ ≤ 1 → ‖φ (x + v) - φ x - φ' v‖ ≤ C * ‖v‖ ^ 2) : HasFDerivAt φ φ' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : E ↦ ‖v‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine .of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) one_pos] with v hv
  simpa using h v (by simpa using hv)

end EntropyAnnealing
