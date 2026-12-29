module

public import EntropyAnnealing.ErrorBound
public import EntropyAnnealing.Bias

/-!
# Convergence to the unregularised problem

* `ExitModel.exists_rate_finite_const`: Theorem 2.11 (finite `A`, constant scheduler `1/S`).
* `ExitModel.BiasRate`: Assumption 2.12.
* `ExitModel.exists_rate_const`: Theorem 2.13 (general `A`, constant scheduler `ln(S+1)/S`).
* `ExitModel.exists_rate_finite_anneal`: Theorem 2.16 (finite `A`, scheduler `1/(1+s)`).
* `ExitModel.tendsto_anneal`, `ExitModel.exists_rate_anneal`: Theorem 2.17 (general `A`, scheduler
  `1/√(1+s)`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open Real (exp log sqrt)
open scoped ENNReal NNReal Topology

noncomputable section

namespace EntropyAnnealing

/-! ### The scheduler `1/(1+s)` -/

section recip

variable {s : ℝ}

lemma hasDerivWithinAt_recip (hs : 0 ≤ s) :
    HasDerivWithinAt (fun s : ℝ ↦ 1 / (1 + s)) (-1 / (1 + s) ^ 2) (Ici 0) s := by
  have h : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + s) ^ 2) s :=
    ((hasDerivAt_id s).const_add 1).inv (by simp only [id]; positivity)
  simpa only [one_div] using h.hasDerivWithinAt

lemma antitoneOn_recip : AntitoneOn (fun s : ℝ ↦ 1 / (1 + s)) (Ici 0) := fun s hs t _ hst ↦
  one_div_le_one_div_of_le (by have : (0 : ℝ) ≤ s := hs; positivity) (by linarith)

lemma intFactor_recip (hs : 0 ≤ s) : intFactor (fun s ↦ 1 / (1 + s)) s = 1 + s := by
  have h1 : ∀ r ∈ uIcc 0 s, HasDerivAt (fun r ↦ log (1 + r)) (1 / (1 + r)) r := fun r hr ↦ by
    rw [uIcc_of_le hs] at hr
    exact ((hasDerivAt_id r).const_add 1).log (by have := hr.1; simp only [id]; positivity)
  have hc : ContinuousOn (fun r : ℝ ↦ 1 / (1 + r)) (uIcc 0 s) := by
    rw [uIcc_of_le hs]
    exact fun r hr ↦ (hasDerivWithinAt_recip hr.1).continuousWithinAt.mono Icc_subset_Ici_self
  rw [intFactor, intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hc.intervalIntegrable]
  simp [Real.exp_log (by positivity : 0 < 1 + s)]

lemma weight_recip (hs : 0 ≤ s) : weight (fun s ↦ 1 / (1 + s)) s = s + s ^ 2 / 2 := by
  rw [weight, intervalIntegral.integral_congr (g := fun r ↦ 1 + r) fun r hr ↦ by
    rw [uIcc_of_le hs] at hr; exact intFactor_recip hr.1]
  rw [intervalIntegral.integral_add (by simp) (by simp)]
  simp

lemma excess_recip_le (hs : 0 ≤ s) {θ : ℝ} (hθ : 0 ≤ θ) :
    excess (fun s ↦ 1 / (1 + s)) θ s ≤ s := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1)
    (f := fun r ↦ max (1 / (1 + r) - θ) 0 * intFactor (fun s ↦ 1 / (1 + s)) r) fun r hr ↦ by
      rw [uIoc_of_le hs] at hr
      have hr0 : 0 < 1 + r := by linarith [hr.1]
      rw [intFactor_recip hr.1.le, Real.norm_of_nonneg (by positivity)]
      calc max (1 / (1 + r) - θ) 0 * (1 + r) ≤ 1 / (1 + r) * (1 + r) :=
            mul_le_mul_of_nonneg_right (max_le (by linarith) (by positivity)) hr0.le
        _ = 1 := div_mul_cancel₀ _ hr0.ne'
  rw [one_mul, sub_zero, abs_of_nonneg hs] at h
  exact (le_abs_self _).trans h

end recip

/-! ### The scheduler `1/√(1+s)` -/

section recipSqrt

variable {s : ℝ}

lemma hasDerivAt_sqrt_one_add (hs : 0 ≤ s) :
    HasDerivAt (fun s : ℝ ↦ √(1 + s)) (1 / (2 * √(1 + s))) s :=
  ((hasDerivAt_id s).const_add 1).sqrt (by simp only [id]; positivity)

lemma hasDerivWithinAt_recipSqrt (hs : 0 ≤ s) :
    HasDerivWithinAt (fun s : ℝ ↦ 1 / √(1 + s)) (-(1 / (2 * √(1 + s))) / √(1 + s) ^ 2)
      (Ici 0) s := by
  have h : HasDerivAt (fun s : ℝ ↦ (√(1 + s))⁻¹) (-(1 / (2 * √(1 + s))) / √(1 + s) ^ 2) s :=
    (hasDerivAt_sqrt_one_add hs).inv (by positivity)
  simpa only [one_div] using h.hasDerivWithinAt

lemma antitoneOn_recipSqrt : AntitoneOn (fun s : ℝ ↦ 1 / √(1 + s)) (Ici 0) := fun s hs t _ hst ↦
  one_div_le_one_div_of_le (by have : (0 : ℝ) ≤ s := hs; positivity)
    (Real.sqrt_le_sqrt (by linarith))

lemma continuousOn_recipSqrt : ContinuousOn (fun s : ℝ ↦ 1 / √(1 + s)) (Ici 0) :=
  fun _ hs ↦ (hasDerivWithinAt_recipSqrt hs).continuousWithinAt

lemma intFactor_recipSqrt (hs : 0 ≤ s) :
    intFactor (fun s ↦ 1 / √(1 + s)) s = exp (2 * √(1 + s) - 2) := by
  have h1 : ∀ r ∈ uIcc 0 s, HasDerivAt (fun r ↦ 2 * √(1 + r)) (1 / √(1 + r)) r := fun r hr ↦ by
    rw [uIcc_of_le hs] at hr
    have hr0 := hr.1
    refine ((hasDerivAt_sqrt_one_add hr.1).const_mul 2).congr_deriv ?_
    field_simp
  have hc : ContinuousOn (fun r : ℝ ↦ 1 / √(1 + r)) (uIcc 0 s) := by
    rw [uIcc_of_le hs]; exact continuousOn_recipSqrt.mono Icc_subset_Ici_self
  rw [intFactor, intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hc.intervalIntegrable]
  simp

lemma weight_recipSqrt (hs : 0 ≤ s) :
    weight (fun s ↦ 1 / √(1 + s)) s = (√(1 + s) - 1 / 2) * exp (2 * √(1 + s) - 2) - 1 / 2 := by
  have h1 : ∀ r ∈ uIcc 0 s, HasDerivAt (fun r ↦ (√(1 + r) - 1 / 2) * exp (2 * √(1 + r) - 2))
      (exp (2 * √(1 + r) - 2)) r := fun r hr ↦ by
    rw [uIcc_of_le hs] at hr
    have hr0 := hr.1
    have h2 := hasDerivAt_sqrt_one_add hr.1
    refine ((h2.sub_const (1 / 2)).mul ((h2.const_mul 2).sub_const 2).exp).congr_deriv ?_
    field_simp; ring
  have hc : Continuous fun r ↦ exp (2 * √(1 + r) - 2) := by fun_prop
  rw [weight, intervalIntegral.integral_congr (g := fun r ↦ exp (2 * √(1 + r) - 2)) fun r hr ↦ by
    rw [uIcc_of_le hs] at hr; exact intFactor_recipSqrt hr.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hc.intervalIntegrable 0 s)]
  norm_num

/-- For `θ = τ_s = 1/√(1+s)`: `∫₀ˢ (τ_r - θ)⁺ exp (∫₀ʳ τ) dr = exp (∫₀ˢ τ) - 1 - θ weight`. -/
lemma excess_recipSqrt (hs : 0 ≤ s) :
    excess (fun s ↦ 1 / √(1 + s)) (1 / √(1 + s)) s
      = exp (2 * √(1 + s) - 2) - 1 - 1 / √(1 + s) * weight (fun s ↦ 1 / √(1 + s)) s := by
  set τ : ℝ → ℝ := fun s ↦ 1 / √(1 + s) with hτ
  have hI := continuousOn_intFactor continuousOn_recipSqrt
  have hsub : uIcc 0 s ⊆ Ici 0 := by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self
  have h1 : IntervalIntegrable (fun r ↦ intFactor τ r * τ r) volume 0 s :=
    ((hI.mul continuousOn_recipSqrt).mono hsub).intervalIntegrable
  have h2 : IntervalIntegrable (fun r ↦ τ s * intFactor τ r) volume 0 s :=
    ((continuousOn_const.mul hI).mono hsub).intervalIntegrable
  have h3 : excess τ (τ s) s = ∫ r in (0 : ℝ)..s, (intFactor τ r * τ r - τ s * intFactor τ r) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hs] at hr
      have h : τ s ≤ τ r := antitoneOn_recipSqrt hr.1 hs hr.2
      change max (τ r - τ s) 0 * intFactor τ r = _
      rw [max_eq_left (sub_nonneg.2 h)]
      ring
  have h4 : ∫ r in (0 : ℝ)..s, intFactor τ r * τ r = intFactor τ s - intFactor τ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
      (hI.mono Icc_subset_Ici_self)
      (fun r hr ↦ (hasDerivWithinAt_intFactor continuousOn_recipSqrt hr.1.le).mono
        (Ioi_subset_Ici hr.1.le)) h1
  change excess τ (τ s) s = _
  rw [h3, intervalIntegral.integral_sub h1 h2, h4, intervalIntegral.integral_const_mul,
    intFactor_recipSqrt hs, intFactor_recipSqrt le_rfl]
  simp [weight, hτ]

/-- The combination of the two terms in the error bound for general action spaces. -/
lemma annealing_bound_recipSqrt (hs : 1 ≤ s) :
    1 / (1 / √(1 + s)) * ((1 + 1 / √(1 + s)) / weight (fun s ↦ 1 / √(1 + s)) s
      + excess (fun s ↦ 1 / √(1 + s)) (1 / √(1 + s)) s / weight (fun s ↦ 1 / √(1 + s)) s)
      ≤ 10 / √(1 + s) := by
  have hs0 : 0 ≤ s := by linarith
  have hu : 4 / 3 ≤ √(1 + s) := Real.le_sqrt_of_sq_le (by linarith)
  rw [excess_recipSqrt hs0]
  set W := weight (fun s ↦ 1 / √(1 + s)) s with hW
  rw [weight_recipSqrt hs0] at hW
  set u := √(1 + s)
  set I := exp (2 * u - 2)
  have hu0 : 0 < u := by linarith
  have hIu : u ≤ I := by have := Real.add_one_le_exp (2 * u - 2); linarith
  have hI0 : 0 < I := Real.exp_pos _
  have hW1 : u * I / 4 ≤ W := by rw [hW]; nlinarith
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW1
  have hP : I - 1 - 1 / u * W ≤ I / (2 * u) := by
    rw [hW]
    have : I / (2 * u) - (I - 1 - 1 / u * ((u - 1 / 2) * I - 1 / 2)) = 1 - 1 / (2 * u) := by
      field_simp; ring
    have h2 : 1 / (2 * u) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have h1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; linarith
  rw [one_div_one_div, ← add_div, mul_div_assoc', div_le_div_iff₀ hW0 hu0]
  calc u * (1 + 1 / u + (I - 1 - 1 / u * W)) * u ≤ u * (2 + I / (2 * u)) * u := by
        gcongr; linarith
    _ = 2 * u * u + u * I / 2 := by field_simp
    _ ≤ 10 * (u * I / 4) := by nlinarith
    _ ≤ 10 * W := by gcongr

end recipSqrt

namespace ExitModel

variable {X A J : Type*} [MeasurableSpace X] [MeasurableSpace A] [NormedAddCommGroup J]
  [NormedSpace ℝ J] {M : ExitModel X A J} [TopologicalSpace A] [SeparableSpace A] [Nonempty A]
  [CompleteSpace J]

/-- `v*_τ - v*_0` in terms of the bias of the Hamiltonian. -/
lemma ev_Vopt_sub_le {τ : ℝ} (hτ : 0 < τ) (x : X) :
    M.ev (M.Vopt τ) x - M.ev M.Vopt₀ x ≤ M.K' * ‖M.bias τ‖ := by
  rw [← Bb.sub_apply, ← map_sub]
  refine (Bb.apply_le _ x).trans ((M.ev.le_opNorm _).trans ?_)
  rw [K', K, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_Vopt_sub_le hτ).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left ((Bb.toLp M.p M.ν).le_opNorm _) M.C_nonneg

/-- Decomposition of the error into optimisation error and regularisation bias. -/
lemma ev_V_sub_le {τ : ℝ} (hτ : 0 < τ) (Z : Bb (X × A)) (x : X) :
    M.ev (M.V (gibbs M.μ Z) 0) x - M.ev M.Vopt₀ x
      ≤ (M.ev (M.Vπ τ Z) x - M.ev (M.Vopt τ) x) + M.K' * ‖M.bias τ‖ := by
  have h1 := ev_V_zero_le (M := M) hτ.le Z x
  have h2 := ev_Vopt_sub_le (M := M) hτ x
  linarith

/-! ### Finite action spaces -/

section finite

variable [Finite A] [MeasurableSingletonClass A]

omit [TopologicalSpace A] [SeparableSpace A] [CompleteSpace J] [MeasurableSingletonClass A] in
variable (M) in
lemma exists_min_mass (hμ : ∀ a, 0 < M.μ.real {a}) : ∃ m > 0, m ≤ 1 ∧ ∀ a, m ≤ M.μ.real {a} := by
  obtain ⟨a₀, h⟩ := Finite.exists_min fun a ↦ M.μ.real {a}
  exact ⟨_, hμ a₀, measureReal_le_one, h⟩

omit [NormedSpace ℝ J] [Finite A] [CompleteSpace J] [NormedAddCommGroup J] in
/-- If each action has mass at least `m`, then `H_τ - H ≤ τ ln (1/m)`. For the uniform distribution
on `N` points this is `τ ln N` (Theorem 2.11). -/
lemma smin_le_hmin_add (μ : Measure A) [IsProbabilityMeasure μ] (q : Bb (X × A)) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ a, m ≤ μ.real {a}) {τ : ℝ} (hτ : 0 < τ) (x : X) :
    smin μ τ q x ≤ hmin q x + log (1 / m) * τ := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun n ↦ ?_
  have h1 := softmin_le_atom (μ := μ) hτ (q.isBdd.section_right x) (hm.trans_le (hμ (denseSeq A n)))
  have h2 : log (1 / μ.real {denseSeq A n}) ≤ log (1 / m) :=
    Real.log_le_log (one_div_pos.2 (hm.trans_le (hμ _))) (one_div_le_one_div_of_le hm (hμ _))
  have h3 := mul_le_mul_of_nonneg_left h2 hτ.le
  rw [smin_apply]
  linarith

omit [Finite A] in
lemma norm_bias_le_of_mass (h : M.IsCont) {m : ℝ} (hm : 0 < m) (hμ : ∀ a, m ≤ M.μ.real {a})
    {τ : ℝ} (hτ : 0 < τ) (hm1 : m ≤ 1) : ‖M.bias τ‖ ≤ log (1 / m) * τ := by
  have hlog : 0 ≤ log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
  refine Bb.norm_le (by positivity) fun x ↦ ?_
  rw [abs_of_nonneg (bias_nonneg h hτ x), bias, Bb.sub_apply, sub_le_iff_le_add']
  exact smin_le_hmin_add M.μ _ hm hμ hτ x

/-- **Finite action spaces, constant scheduler** (Theorem 2.11). -/
theorem exists_rate_finite_const (h : M.IsCont) (hμ : ∀ a, 0 < M.μ.real {a}) (Z₀ : Bb (X × A)) :
    ∃ C ≥ 0, ∀ S > 1, ∀ Z : ℝ → Bb (X × A), Z 0 = Z₀ → M.IsFlow (fun _ ↦ 1 / S) Z →
      ∀ s ≥ S, ∀ x, 0 ≤ M.ev (M.V (gibbs M.μ (Z s)) 0) x - M.ev M.Vopt₀ x ∧
        M.ev (M.V (gibbs M.μ (Z s)) 0) x - M.ev M.Vopt₀ x ≤ C / S := by
  obtain ⟨C, hC, hb⟩ := M.exists_bound_of_finite Z₀
  obtain ⟨m, hm, hm1, hma⟩ := M.exists_min_mass hμ
  have hlog : 0 ≤ log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
  have hK := M.K'_nonneg
  refine ⟨C + M.K' * log (1 / m), by positivity, fun S hS Z hZ0 hZ s hs x ↦
    ⟨sub_nonneg.2 (ev_Vopt₀_le h _ x), ?_⟩⟩
  have hS0 : 0 < S := by linarith
  have hθ : 0 < 1 / S := by positivity
  have h1 := hb _ (fun _ ↦ 0) Z (fun s _ ↦ hasDerivWithinAt_const s _ _) (fun _ _ _ _ _ ↦ le_rfl)
    hZ0 hZ s (by linarith) _ hθ x
  rw [excess_const, zero_div, add_zero, weight_const hθ.ne'] at h1
  have h2 : 1 ≤ 1 / S * s := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hS0]; linarith
  have h3 : (1 : ℝ) ≤ exp (1 / S * s) - 1 := by
    have := Real.add_one_le_exp (1 / S * s); linarith
  have h4 : 1 / ((exp (1 / S * s) - 1) / (1 / S)) ≤ 1 / S := by
    rw [one_div_div]; exact div_le_self hθ.le h3
  have h5 := ev_V_sub_le (M := M) hθ (Z s) x
  have h6 := mul_le_mul_of_nonneg_left (norm_bias_le_of_mass h hm hma hθ hm1) hK
  have h7 := mul_le_mul_of_nonneg_left h4 hC.le
  calc _ ≤ C * (1 / S) + M.K' * (log (1 / m) * (1 / S)) := by linarith
    _ = _ := by ring

/-- **Finite action spaces, annealed scheduler** (Theorem 2.16). -/
theorem exists_rate_finite_anneal (h : M.IsCont) (hμ : ∀ a, 0 < M.μ.real {a}) (Z₀ : Bb (X × A)) :
    ∃ C > 0, ∀ Z : ℝ → Bb (X × A), Z 0 = Z₀ → M.IsFlow (fun s ↦ 1 / (1 + s)) Z →
      ∀ s > 1, ∀ x, 0 ≤ M.ev (M.V (gibbs M.μ (Z s)) 0) x - M.ev M.Vopt₀ x ∧
        M.ev (M.V (gibbs M.μ (Z s)) 0) x - M.ev M.Vopt₀ x ≤ C / s := by
  obtain ⟨C, hC, hb⟩ := M.exists_bound_of_finite Z₀
  obtain ⟨m, hm, hm1, hma⟩ := M.exists_min_mass hμ
  have hlog : 0 ≤ log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
  have hK := M.K'_nonneg
  refine ⟨4 * C + M.K' * log (1 / m), by positivity, fun Z hZ0 hZ s hs x ↦
    ⟨sub_nonneg.2 (ev_Vopt₀_le h _ x), ?_⟩⟩
  have hs0 : 0 < s := by linarith
  have hθ : 0 < 1 / (1 + s) := by positivity
  have h1 := hb _ _ Z (fun s hs ↦ hasDerivWithinAt_recip hs) antitoneOn_recip hZ0 hZ s hs0 _ hθ x
  rw [weight_recip hs0.le] at h1
  have hW : 0 < s + s ^ 2 / 2 := by positivity
  have h2 : 1 / (s + s ^ 2 / 2) + excess (fun s ↦ 1 / (1 + s)) (1 / (1 + s)) s / (s + s ^ 2 / 2)
      ≤ 4 / s := by
    rw [← add_div, div_le_div_iff₀ hW hs0]
    nlinarith [excess_recip_le hs0.le hθ.le]
  have h3 := ev_V_sub_le (M := M) hθ (Z s) x
  have h4 := mul_le_mul_of_nonneg_left (norm_bias_le_of_mass h hm hma hθ hm1) hK
  have h5 := mul_le_mul_of_nonneg_left h2 hC.le
  have h6 : M.K' * (log (1 / m) * (1 / (1 + s))) ≤ M.K' * (log (1 / m) * (1 / s)) := by
    gcongr; linarith
  calc _ ≤ C * (4 / s) + M.K' * (log (1 / m) * (1 / s)) := by linarith
    _ = _ := by ring

end finite

/-! ### General action spaces -/

variable (M) in
/-- Assumption 2.12: `H_τ - H ≤ C τ (ln (1/τ))^α` along `v*_0`, for `τ ∈ (0, τ_max]`. -/
def BiasRate (α : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ τmax ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioc 0 τmax, ∀ x, M.bias τ x ≤ C * τ * log (1 / τ) ^ α

omit [Nonempty A] [SeparableSpace A] [TopologicalSpace A] [CompleteSpace J] in
lemma eventually_log_div_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ S : ℝ in atTop, log (S + 1) / S ≤ ε := by
  have h1 : Tendsto (fun S : ℝ ↦ log (S + 1) / (S + 1)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp (tendsto_atTop_add_const_right _ 1
      tendsto_id)
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 1] with S h2 h3
  have h4 : log (S + 1) < ε / 2 * (S + 1) := (div_lt_iff₀ (by linarith)).1 h2
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **General action spaces, constant scheduler** (Theorem 2.13). -/
theorem exists_rate_const (h : M.IsCont) {α : ℝ} (hα : 0 ≤ α) (hrate : M.BiasRate α)
    (Z₀ : Bb (X × A)) :
    ∃ C ≥ 0, ∃ S₀ > 1, ∀ S ≥ S₀, ∀ Z : ℝ → Bb (X × A), Z 0 = Z₀ →
      M.IsFlow (fun _ ↦ log (S + 1) / S) Z →
      ∀ s ≥ S, ∀ x, 0 ≤ M.ev (M.V (gibbs M.μ (Z s)) 0) x - M.ev M.Vopt₀ x ∧
        M.ev (M.V (gibbs M.μ (Z s)) 0) x - M.ev M.Vopt₀ x ≤ C * (log S ^ (α + 1) / S) := by
  obtain ⟨C, hC, hb⟩ := M.exists_bound Z₀
  obtain ⟨B, hB, τm, hτm, hbias⟩ := hrate
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (eventually_log_div_le hτm.1)
  have hK := M.K'_nonneg
  refine ⟨2 * C + 2 * M.K' * B, by positivity, max S₁ 3, by
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun S hS Z hZ0 hZ s hs x ↦
    ⟨sub_nonneg.2 (ev_Vopt₀_le h _ x), ?_⟩⟩
  have hS3 : 3 ≤ S := (le_max_right _ _).trans hS
  have hS0 : 0 < S := by linarith
  have hlogS : 1 ≤ log S := by
    rw [Real.le_log_iff_exp_le hS0]
    exact Real.exp_one_lt_d9.le.trans (by linarith)
  have hlogS1 : 1 ≤ log (S + 1) := hlogS.trans (Real.log_le_log hS0 (by linarith))
  set θ := log (S + 1) / S with hθdef
  have hθ : 0 < θ := by positivity
  have hθm : θ ≤ τm := hS₁ S ((le_max_left _ _).trans hS)
  have hθ1 : θ ≤ 1 := hθm.trans hτm.2.le
  have h1 := hb _ (fun _ ↦ 0) Z (fun s _ ↦ hasDerivWithinAt_const s _ _) (fun _ _ _ _ _ ↦ le_rfl)
    hZ0 hZ s (by linarith) _ hθ x
  rw [excess_const, zero_div, add_zero, weight_const hθ.ne'] at h1
  have h2 : S ≤ exp (θ * s) - 1 := by
    have h3 : log (S + 1) ≤ θ * s := by
      rw [hθdef, div_mul_eq_mul_div, le_div_iff₀ hS0]; gcongr
    have := (Real.log_le_iff_le_exp (by linarith)).1 h3
    linarith
  have h4 : C / θ * ((1 + θ) / ((exp (θ * s) - 1) / θ)) ≤ 2 * C / S := by
    have h5 : C / θ * ((1 + θ) / ((exp (θ * s) - 1) / θ)) = C * (1 + θ) / (exp (θ * s) - 1) := by
      field_simp
    rw [h5]
    refine div_le_div₀ (by positivity) ?_ hS0 h2
    nlinarith
  have h5 : ‖M.bias θ‖ ≤ B * θ * log S ^ α := by
    refine Bb.norm_le (by positivity) fun y ↦ ?_
    rw [abs_of_nonneg (bias_nonneg h hθ y)]
    refine (hbias θ ⟨hθ, hθm⟩ y).trans ?_
    have h6 : 0 ≤ log (1 / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
    gcongr
    rw [hθdef, one_div_div]
    exact div_le_self hS0.le hlogS1
  have h7 : θ ≤ 2 * log S / S := by
    rw [hθdef]
    gcongr
    calc log (S + 1) ≤ log (S ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * log S := by rw [Real.log_pow]; norm_num
  have h8 : log S ^ (α + 1) = log S ^ α * log S := Real.rpow_add_one (by linarith) α
  have h9 : 1 ≤ log S ^ (α + 1) := Real.one_le_rpow hlogS (by linarith)
  have h10 := ev_V_sub_le (M := M) hθ (Z s) x
  have h11 := mul_le_mul_of_nonneg_left h5 hK
  have h12 : M.K' * (B * θ * log S ^ α) ≤ M.K' * (B * (2 * log S / S) * log S ^ α) := by gcongr
  have h13 : 2 * C / S ≤ 2 * C * (log S ^ (α + 1) / S) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hS0.le
    nlinarith
  calc _ ≤ 2 * C * (log S ^ (α + 1) / S) + M.K' * (B * (2 * log S / S) * log S ^ α) := by linarith
    _ = _ := by rw [h8]; ring

omit [TopologicalSpace A] [SeparableSpace A] [Nonempty A] in
/-- The optimisation error for the scheduler `1/√(1+s)`. -/
lemma exists_opt_error_anneal (M : ExitModel X A J) (Z₀ : Bb (X × A)) :
    ∃ C > 0, ∀ Z : ℝ → Bb (X × A), Z 0 = Z₀ → M.IsFlow (fun s ↦ 1 / √(1 + s)) Z →
      ∀ s ≥ 1, ∀ x, M.ev (M.Vπ (1 / √(1 + s)) (Z s)) x - M.ev (M.Vopt (1 / √(1 + s))) x
        ≤ C / √(1 + s) := by
  obtain ⟨C, hC, hb⟩ := M.exists_bound Z₀
  refine ⟨10 * C, by positivity, fun Z hZ0 hZ s hs x ↦ ?_⟩
  have hs0 : 0 < s := by linarith
  have h1 := hb _ _ Z (fun s hs ↦ hasDerivWithinAt_recipSqrt hs) antitoneOn_recipSqrt hZ0 hZ s hs0
    (1 / √(1 + s)) (by positivity) x
  have h2 := mul_le_mul_of_nonneg_left (annealing_bound_recipSqrt hs) hC.le
  refine h1.trans ((le_of_eq ?_).trans (h2.trans_eq ?_)) <;> ring

/-- **General action spaces, annealed scheduler: convergence** (Theorem 2.17), uniformly in `x`. -/
theorem tendsto_anneal [OpensMeasurableSpace A] [M.μ.IsOpenPosMeasure] (h : M.IsCont)
    (hp : M.p ≠ ∞) {Z : ℝ → Bb (X × A)} (hZ : M.IsFlow (fun s ↦ 1 / √(1 + s)) Z) :
    Tendsto (fun s ↦ M.ev (M.V (gibbs M.μ (Z s)) 0)) atTop (𝓝 (M.ev M.Vopt₀)) := by
  obtain ⟨C, hC, hb⟩ := exists_opt_error_anneal M (Z 0)
  have h1 : Tendsto (fun s : ℝ ↦ √(1 + s)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 : Tendsto (fun s : ℝ ↦ 1 / √(1 + s)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h1.const_div_atTop 1, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact one_div_pos.2 (Real.sqrt_pos.2 (by linarith))
  have h3 : Tendsto (fun s : ℝ ↦ C / √(1 + s) + ‖M.ev‖ * ‖M.Vopt (1 / √(1 + s)) - M.Vopt₀‖) atTop
      (𝓝 0) := by
    have h4 := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_Vopt h hp)).comp h2).const_mul ‖M.ev‖
    simpa using (h1.const_div_atTop C).add h4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h3
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hθ : 0 < 1 / √(1 + s) := by positivity
  refine Bb.norm_le (by positivity) fun x ↦ ?_
  rw [Bb.sub_apply, abs_of_nonneg (sub_nonneg.2 (ev_Vopt₀_le h _ x))]
  have h5 := ev_V_zero_le (M := M) hθ.le (Z s) x
  have h6 := hb Z rfl hZ s hs x
  have h7 : M.ev (M.Vopt (1 / √(1 + s))) x - M.ev M.Vopt₀ x
      ≤ ‖M.ev‖ * ‖M.Vopt (1 / √(1 + s)) - M.Vopt₀‖ := by
    rw [← Bb.sub_apply, ← map_sub]
    exact (Bb.apply_le _ x).trans (M.ev.le_opNorm _)
  linarith

/-- **General action spaces, annealed scheduler: rate** (Theorem 2.17). -/
theorem exists_rate_anneal (h : M.IsCont) {α : ℝ} (hα : 0 ≤ α) (hrate : M.BiasRate α)
    (Z₀ : Bb (X × A)) :
    ∃ C > 0, ∀ Z : ℝ → Bb (X × A), Z 0 = Z₀ → M.IsFlow (fun s ↦ 1 / √(1 + s)) Z →
      ∀ s ≥ 2, ∀ x, 0 ≤ M.ev (M.V (gibbs M.μ (Z s)) 0) x - M.ev M.Vopt₀ x ∧
        M.ev (M.V (gibbs M.μ (Z s)) 0) x - M.ev M.Vopt₀ x ≤ C * log s ^ α / √s := by
  obtain ⟨C, hC, hb⟩ := exists_opt_error_anneal M Z₀
  obtain ⟨B, hB, τm, hτm, hbias⟩ := hrate
  have hK := M.K'_nonneg
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlog2' : 0 < log 2 ^ α := Real.rpow_pos_of_pos hlog2 α
  have hτ0 := hτm.1
  set D := 2 * ‖M.q M.Vopt₀‖
  refine ⟨C / log 2 ^ α + M.K' * B + M.K' * D / τm / log 2 ^ α, by positivity,
    fun Z hZ0 hZ s hs x ↦ ⟨sub_nonneg.2 (ev_Vopt₀_le h _ x), ?_⟩⟩
  have hs0 : 0 < s := by linarith
  have hsq : 0 < √s := Real.sqrt_pos.2 hs0
  have hlogs : log 2 ≤ log s := Real.log_le_log (by norm_num) hs
  have hlogs0 : 0 < log s := hlog2.trans_le hlogs
  have hpow : log 2 ^ α ≤ log s ^ α := Real.rpow_le_rpow hlog2.le hlogs hα
  have hpow0 : 0 < log s ^ α := hlog2'.trans_le hpow
  have hsq1 : √s ≤ √(1 + s) := Real.sqrt_le_sqrt (by linarith)
  have hθ : 0 < 1 / √(1 + s) := by positivity
  have h1 := ev_V_sub_le (M := M) hθ (Z s) x
  have h2 := hb Z hZ0 hZ s (by linarith) x
  have h3 : C / √(1 + s) ≤ C / log 2 ^ α * (log s ^ α / √s) := by
    have : 1 ≤ log s ^ α / log 2 ^ α := by rwa [one_le_div hlog2']
    calc C / √(1 + s) ≤ C / √s := by gcongr
      _ = C / √s * 1 := (mul_one _).symm
      _ ≤ C / √s * (log s ^ α / log 2 ^ α) := by gcongr
      _ = _ := by ring
  have h4 : ‖M.bias (1 / √(1 + s))‖ ≤ (B + D / τm / log 2 ^ α) * (log s ^ α / √s) := by
    rcases le_total (1 / √(1 + s)) τm with hle | hle
    · refine Bb.norm_le (by positivity) fun y ↦ ?_
      rw [abs_of_nonneg (bias_nonneg h hθ y)]
      refine (hbias _ ⟨hθ, hle⟩ y).trans ?_
      have h5 : log (1 / (1 / √(1 + s))) = log (1 + s) / 2 := by
        rw [one_div_one_div, Real.log_sqrt (by linarith)]
      have h6 : log (1 + s) / 2 ≤ log s := by
        have : log (1 + s) ≤ log (s ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        rw [Real.log_pow] at this
        push_cast at this
        linarith
      have h7 : 0 ≤ log (1 + s) / 2 := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
      rw [h5]
      calc B * (1 / √(1 + s)) * (log (1 + s) / 2) ^ α ≤ B * (1 / √s) * log s ^ α := by gcongr
        _ = B * (log s ^ α / √s) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ D / τm / log 2 ^ α := by positivity
          linarith
    · have h5 : √s * τm ≤ 1 := by
        have h6 : √(1 + s) * τm ≤ 1 := by
          rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 hle
        nlinarith
      refine (norm_bias_le hθ).trans ?_
      calc D = D / τm / log 2 ^ α * (τm * log 2 ^ α) := by field_simp
        _ ≤ D / τm / log 2 ^ α * (log s ^ α / √s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ hsq]
          calc τm * log 2 ^ α * √s = √s * τm * log 2 ^ α := by ring
            _ ≤ 1 * log s ^ α := by gcongr
            _ = _ := one_mul _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hK
  calc _ ≤ C / log 2 ^ α * (log s ^ α / √s)
        + M.K' * ((B + D / τm / log 2 ^ α) * (log s ^ α / √s)) := by linarith
    _ = _ := by ring

end ExitModel

end EntropyAnnealing
