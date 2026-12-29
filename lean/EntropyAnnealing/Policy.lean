module

public import EntropyAnnealing.BddFunctions
public import EntropyAnnealing.Tilted
public import EntropyAnnealing.KLMeasurable

/-!
# Policies

* `avg κ q = ∫ q(·, a) κ(da | ·)`, as a continuous linear map `B_b(X × A) → B_b(X)`.
* `gibbs μ Z`: the policy `𝛑(Z)(da | x) ∝ exp (Z(x, a)) μ(da)`.
* `lme μ Z = log ∫ exp (Z(·, a)) μ(da)`.
* `kl μ Z = KL(𝛑(Z) | μ)` and `klRel μ κ Z`.
* `hasFDerivAt_avg_gibbs`, `hasFDerivAt_lme`: `Z ↦ avg (gibbs μ Z)` (in the operator norm) and
  `lme μ` are Fréchet differentiable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open Real (exp log)
open scoped ENNReal Topology

noncomputable section

namespace EntropyAnnealing

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

/-! ### Averages over a policy -/

/-- `avg κ q (x) = ∫ q(x, a) κ(da | x)`. -/
def avg (κ : Kernel X A) [IsMarkovKernel κ] : Bb (X × A) →L[ℝ] Bb X :=
  LinearMap.mkContinuous
    { toFun q := .mk (fun x ↦ ∫ a, q (x, a) ∂κ x) (q.isBdd.integral_kernel κ)
      map_add' q r := Bb.ext fun x ↦ integral_add ((q.isBdd.section_right x).integrable _)
        ((r.isBdd.section_right x).integrable _)
      map_smul' c q := Bb.ext fun x ↦ integral_const_mul _ _ }
    1 fun q ↦ by
      rw [one_mul]
      exact Bb.norm_le (norm_nonneg q) fun x ↦ abs_integral_le_of_bdd fun a ↦ q.abs_apply_le _

section avg

variable {κ κ' : Kernel X A} [IsMarkovKernel κ] [IsMarkovKernel κ'] {q r : Bb (X × A)}

lemma avg_apply (κ : Kernel X A) [IsMarkovKernel κ] (q : Bb (X × A)) (x : X) :
    avg κ q x = ∫ a, q (x, a) ∂κ x := rfl

lemma norm_avg_le (κ : Kernel X A) [IsMarkovKernel κ] : ‖avg κ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma norm_avg_apply_le (κ : Kernel X A) [IsMarkovKernel κ] (q : Bb (X × A)) :
    ‖avg κ q‖ ≤ ‖q‖ := by simpa using (avg κ).le_of_opNorm_le (norm_avg_le κ) q

lemma avg_mono {x : X} (h : ∀ a, q (x, a) ≤ r (x, a)) : avg κ q x ≤ avg κ r x :=
  integral_mono ((q.isBdd.section_right x).integrable _) ((r.isBdd.section_right x).integrable _) h

lemma avg_le_of_le {x : X} {C : ℝ} (h : ∀ a, q (x, a) ≤ C) : avg κ q x ≤ C := by
  simpa [avg_apply] using integral_mono (μ := κ x) ((q.isBdd.section_right x).integrable _)
    (integrable_const C) h

lemma le_avg_of_le {x : X} {C : ℝ} (h : ∀ a, C ≤ q (x, a)) : C ≤ avg κ q x := by
  simpa [avg_apply] using integral_mono (μ := κ x) (integrable_const C)
    ((q.isBdd.section_right x).integrable _) h

/-- Mixtures of policies, with weights which depend on the state. -/
lemma exists_mix (κ κ' : Kernel X A) [IsMarkovKernel κ] [IsMarkovKernel κ'] {θ : X → ℝ}
    (hθm : Measurable θ) (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x, θ x ≤ 1) :
    ∃ (η : Kernel X A) (_ : IsMarkovKernel η), ∀ (q : Bb (X × A)) (x : X),
      avg η q x = (1 - θ x) * avg κ q x + θ x * avg κ' q x := by
  let η : Kernel X A :=
    { toFun x := ENNReal.ofReal (1 - θ x) • κ x + ENNReal.ofReal (θ x) • κ' x
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ((measurable_const.sub hθm).ennreal_ofReal.mul (κ.measurable_coe hs)).add
          (hθm.ennreal_ofReal.mul (κ'.measurable_coe hs)) }
  have hη : IsMarkovKernel η := ⟨fun x ↦ ⟨by
    change (ENNReal.ofReal (1 - θ x) • κ x + ENNReal.ofReal (θ x) • κ' x) Set.univ = 1
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (hθ1 x)) (hθ0 x)]; simp⟩⟩
  refine ⟨η, hη, fun q x ↦ ?_⟩
  change ∫ a, q (x, a) ∂(ENNReal.ofReal (1 - θ x) • κ x + ENNReal.ofReal (θ x) • κ' x) = _
  have hi := fun (ν : Measure A) [IsFiniteMeasure ν] ↦ (q.isBdd.section_right x).integrable ν
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hθ1 x)), ENNReal.toReal_ofReal (hθ0 x)]
  rfl

/-- A measurable function lying between two averages of `q` is an average of `q`. -/
lemma exists_avg_eq {m : Bb X} (h : ∀ x, avg κ q x ≤ m x) (h' : ∀ x, m x ≤ avg κ' q x) :
    ∃ (η : Kernel X A) (_ : IsMarkovKernel η), avg η q = m := by
  set l := avg κ q
  set u := avg κ' q
  let θ : X → ℝ := fun x ↦ (m x - l x) / (u x - l x)
  obtain ⟨η, hη, hη'⟩ := exists_mix κ κ' (θ := θ)
    ((m.measurable.sub l.measurable).div (u.measurable.sub l.measurable))
    (fun x ↦ div_nonneg (sub_nonneg.2 (h x)) (sub_nonneg.2 ((h x).trans (h' x))))
    (fun x ↦ div_le_one_of_le₀ (sub_le_sub_right (h' x) _) (sub_nonneg.2 ((h x).trans (h' x))))
  refine ⟨η, hη, Bb.ext fun x ↦ ?_⟩
  rw [hη']
  change (1 - θ x) * l x + θ x * u x = m x
  by_cases hul : u x - l x = 0
  · have := h x; have := h' x
    have h2 : m x = l x := by linarith
    simp [θ, hul, h2]
  · have : θ x * (u x - l x) = m x - l x := div_mul_cancel₀ _ hul
    linear_combination this

end avg

/-! ### Gibbs policies -/

variable (μ : Measure A) [IsProbabilityMeasure μ]

/-- The policy `𝛑(Z)(da | x) = exp (Z(x, a)) μ(da) / ∫ exp (Z(x, a')) μ(da')`. -/
def gibbs (Z : Bb (X × A)) : Kernel X A where
  toFun x := μ.tilted fun a ↦ Z (x, a)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
    simp_rw [tilted_apply' μ _ ht]
    have h1 : Measurable fun x ↦ ∫ a, exp (Z (x, a)) ∂μ :=
      (StronglyMeasurable.integral_prod_right' (f := fun x : X × A ↦ exp (Z x))
        (by fun_prop : Measurable _).stronglyMeasurable).measurable
    exact Measurable.lintegral_prod_right'
      (f := fun x : X × A ↦ ENNReal.ofReal (exp (Z x) / ∫ a, exp (Z (x.1, a)) ∂μ))
      (Z.measurable.exp.div (h1.comp measurable_fst)).ennreal_ofReal

lemma gibbs_apply (Z : Bb (X × A)) (x : X) : gibbs μ Z x = μ.tilted fun a ↦ Z (x, a) := rfl

lemma integrable_exp_section (Z : Bb (X × A)) (x : X) (ν : Measure A) [IsFiniteMeasure ν] :
    Integrable (fun a ↦ exp (Z (x, a))) ν :=
  integrable_exp_of_bdd (Z.isBdd.section_right x).1 fun _ ↦ Z.abs_apply_le _

instance (Z : Bb (X × A)) : IsMarkovKernel (gibbs μ Z) :=
  ⟨fun x ↦ isProbabilityMeasure_tilted (integrable_exp_section Z x μ)⟩

/-- `lme μ Z (x) = log ∫ exp (Z(x, a)) μ(da)`. -/
def lme (Z : Bb (X × A)) : Bb X :=
  .mk (fun x ↦ log (∫ a, exp (Z (x, a)) ∂μ)) (Z.isBdd.log_integral_exp μ)

lemma lme_apply (Z : Bb (X × A)) (x : X) : lme μ Z x = log (∫ a, exp (Z (x, a)) ∂μ) := rfl

lemma norm_lme_le (Z : Bb (X × A)) : ‖lme μ Z‖ ≤ ‖Z‖ :=
  Bb.norm_le (norm_nonneg Z) fun x ↦
    abs_log_integral_exp_le (Z.isBdd.section_right x).1 fun _ ↦ Z.abs_apply_le _

/-- `KL(𝛑(Z) | μ)`, see `kl_apply`. -/
def kl (Z : Bb (X × A)) : Bb X := avg (gibbs μ Z) Z - lme μ Z

lemma kl_apply (Z : Bb (X × A)) (x : X) : kl μ Z x = (klDiv (gibbs μ Z x) μ).toReal := by
  rw [gibbs_apply, toReal_klDiv_tilted (Z.isBdd.section_right x).1 fun _ ↦ Z.abs_apply_le _,
    integral_llr_tilted (Z.isBdd.section_right x).1 fun _ ↦ Z.abs_apply_le _]
  rfl

lemma klDiv_gibbs_ne_top (Z : Bb (X × A)) (x : X) : klDiv (gibbs μ Z x) μ ≠ ∞ :=
  klDiv_tilted_ne_top (Z.isBdd.section_right x).1 fun _ ↦ Z.abs_apply_le _

lemma kl_nonneg (Z : Bb (X × A)) (x : X) : 0 ≤ kl μ Z x := by
  rw [kl_apply]; exact ENNReal.toReal_nonneg

lemma norm_kl_le (Z : Bb (X × A)) : ‖kl μ Z‖ ≤ 2 * ‖Z‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_avg_apply_le _ _) (norm_lme_le μ Z))

/-- `KL(κ | 𝛑(Z)) - KL(κ | μ) = lme μ Z - avg κ Z`, if one of the divergences is finite. For
`κ = 𝛑(Y)` this gives `klRel μ Y Z = KL(𝛑(Y) | 𝛑(Z))`, see `klRel_apply`. -/
def klRel (Y Z : Bb (X × A)) : Bb X := kl μ Y - avg (gibbs μ Y) Z + lme μ Z

lemma klRel_apply (Y Z : Bb (X × A)) (x : X) :
    klRel μ Y Z x = (klDiv (gibbs μ Y x) (gibbs μ Z x)).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 (klDiv_gibbs_ne_top μ Y x)
  have he := integrable_exp_section Z x μ
  have := isProbabilityMeasure_tilted he
  rw [klRel, Bb.add_apply, Bb.sub_apply, kl_apply, gibbs_apply μ Z,
    toReal_klDiv_of_measure_eq hac (measure_univ.trans measure_univ.symm),
    toReal_klDiv_of_measure_eq (hac.trans (absolutelyContinuous_tilted he))
      (measure_univ.trans measure_univ.symm)]
  rw [integral_llr_tilted_right hac ((Z.isBdd.section_right x).integrable _) he hint]
  rfl

lemma klRel_nonneg (Y Z : Bb (X × A)) (x : X) : 0 ≤ klRel μ Y Z x := by
  rw [klRel_apply]; exact ENNReal.toReal_nonneg

lemma klRel_le (Y Z : Bb (X × A)) (x : X) : klRel μ Y Z x ≤ kl μ Y x + 2 * ‖Z‖ := by
  have h1 := (abs_le.1 ((avg (gibbs μ Y) Z).abs_apply_le x)).1
  have h2 := (lme μ Z).apply_le x
  have h3 := norm_avg_apply_le (gibbs μ Y) Z
  have h4 := norm_lme_le μ Z
  simp only [klRel, Bb.add_apply, Bb.sub_apply]
  linarith

/-! ### Dependence on `Z` -/

lemma gibbs_add (Z h : Bb (X × A)) (x : X) :
    gibbs μ (Z + h) x = (gibbs μ Z x).tilted fun a ↦ h (x, a) := by
  rw [gibbs_apply, gibbs_apply, tilted_tilted (integrable_exp_section Z x μ)]
  rfl

lemma lme_add (Z h : Bb (X × A)) (x : X) :
    lme μ (Z + h) x = lme μ Z x + log (∫ a, exp (h (x, a)) ∂gibbs μ Z x) := by
  have hZ := integral_exp_pos_of_bdd (μ := μ) (Z.isBdd.section_right x).1
    fun a ↦ Z.abs_apply_le (x, a)
  have hZh := integral_exp_pos_of_bdd (μ := μ) ((Z + h).isBdd.section_right x).1
    fun a ↦ (Z + h).abs_apply_le (x, a)
  have h1 : ∫ a, exp (h (x, a)) ∂gibbs μ Z x
      = (∫ a, exp ((Z + h) (x, a)) ∂μ) / ∫ a, exp (Z (x, a)) ∂μ := by
    rw [gibbs_apply, integral_tilted, ← integral_div]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    simp only [Bb.add_apply, Real.exp_add, smul_eq_mul]; ring
  rw [h1, Real.log_div hZh.ne' hZ.ne', lme_apply, lme_apply]; ring

/-- The covariance form of the derivative of `Z ↦ avg (𝛑(Z))`: `h` is mapped to
`w ↦ avg (𝛑(Z)) (h w) - avg (𝛑(Z)) h * avg (𝛑(Z)) w`. -/
def covCLM (Z : Bb (X × A)) : Bb (X × A) →L[ℝ] Bb (X × A) →L[ℝ] Bb X :=
  ((ContinuousLinearMap.compL ℝ _ _ _ (avg (gibbs μ Z))).comp (ContinuousLinearMap.mul ℝ _))
    - ((ContinuousLinearMap.compL ℝ _ _ _).flip (avg (gibbs μ Z))).comp
        ((ContinuousLinearMap.mul ℝ _).comp (avg (gibbs μ Z)))

lemma covCLM_apply (Z h w : Bb (X × A)) :
    covCLM μ Z h w = avg (gibbs μ Z) (h * w) - avg (gibbs μ Z) h * avg (gibbs μ Z) w := rfl

/-- `Z ↦ avg (𝛑(Z))` is Fréchet differentiable in the operator norm. -/
theorem hasFDerivAt_avg_gibbs (Z : Bb (X × A)) :
    HasFDerivAt (fun Z ↦ avg (gibbs μ Z)) (covCLM μ Z) Z := by
  refine hasFDerivAt_of_sq (C := 18) fun h hh ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  refine Bb.norm_le (by positivity) fun x ↦ ?_
  have := abs_integral_tilted_sub_sub_le (ν := gibbs μ Z x) (w := fun a ↦ w (x, a))
    (h := fun a ↦ h (x, a)) (w.isBdd.section_right x).1 (fun a ↦ w.abs_apply_le _)
    (h.isBdd.section_right x).1 (fun a ↦ h.abs_apply_le _) hh
  rw [← gibbs_add] at this
  simp only [mul_comm (w _)] at this
  rw [mul_comm (∫ a, w (x, a) ∂gibbs μ Z x)] at this
  exact this.trans_eq (by ring)

/-- `lme μ` is Fréchet differentiable with derivative `avg (𝛑(Z))`. -/
theorem hasFDerivAt_lme (Z : Bb (X × A)) : HasFDerivAt (lme μ) (avg (gibbs μ Z)) Z := by
  refine hasFDerivAt_of_sq (C := 20) fun h hh ↦ Bb.norm_le (by positivity) fun x ↦ ?_
  have h1 := log_integral_exp_sub_le_sq (ν := gibbs μ Z x) (h := fun a ↦ h (x, a))
    (h.isBdd.section_right x).1 (fun a ↦ h.abs_apply_le _) hh
  have h2 := integral_le_log_integral_exp (ν := gibbs μ Z x) (h := fun a ↦ h (x, a))
    (h.isBdd.section_right x).1 (fun a ↦ h.abs_apply_le _)
  have h3 : (lme μ (Z + h) - lme μ Z - avg (gibbs μ Z) h) x
      = log (∫ a, exp (h (x, a)) ∂gibbs μ Z x) - ∫ a, h (x, a) ∂gibbs μ Z x := by
    rw [Bb.sub_apply, Bb.sub_apply, lme_add, avg_apply]; ring
  rw [h3, abs_of_nonneg (sub_nonneg.2 h2)]
  exact h1

/-- `Z ↦ avg (𝛑(Z))` is Lipschitz in the operator norm. -/
lemma norm_avg_gibbs_sub_le (Z Z' : Bb (X × A)) :
    ‖avg (gibbs μ Z) - avg (gibbs μ Z')‖ ≤ 20 * ‖Z - Z'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rcases le_total ‖Z - Z'‖ 1 with h1 | h1
  · refine Bb.norm_le (by positivity) fun x ↦ ?_
    have := abs_integral_tilted_sub_le (ν := gibbs μ Z' x) (w := fun a ↦ w (x, a))
      (h := fun a ↦ (Z - Z') (x, a)) (w.isBdd.section_right x).1 (fun a ↦ w.abs_apply_le _)
      ((Z - Z').isBdd.section_right x).1 (fun a ↦ (Z - Z').abs_apply_le _) h1
    rw [← gibbs_add, add_sub_cancel] at this
    exact this.trans_eq (by ring)
  · have h2 : ‖(avg (gibbs μ Z) - avg (gibbs μ Z')) w‖ ≤ ‖w‖ + ‖w‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_avg_apply_le _ _) (norm_avg_apply_le _ _))
    nlinarith [norm_nonneg w]

lemma norm_lme_sub_le (Z Z' : Bb (X × A)) : ‖lme μ Z - lme μ Z'‖ ≤ ‖Z - Z'‖ := by
  refine Bb.norm_le (norm_nonneg _) fun x ↦ ?_
  have h := lme_add μ Z' (Z - Z') x
  rw [add_sub_cancel] at h
  rw [Bb.sub_apply, h, add_sub_cancel_left]
  exact abs_log_integral_exp_le ((Z - Z').isBdd.section_right x).1
    fun a ↦ (Z - Z').abs_apply_le _

end EntropyAnnealing
