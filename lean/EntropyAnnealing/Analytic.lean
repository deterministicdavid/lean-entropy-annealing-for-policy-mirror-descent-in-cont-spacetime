module

public import EntropyAnnealing.Setting

/-!
# From the coefficients to the abstract model

`ControlProblem.model D hE` is the `ExitModel` of the control problem `D`, where `hE` is the
theorem on linear Dirichlet problems. `ControlProblem.solves_iff` translates the abstract
equation `ExitModel.Solves` into `½ tr(σσᵀ D²u) + m = 0` almost everywhere in `O`, `u = g` on `∂O`,
for `u ∈ W^{2,p}(O)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace EntropyAnnealing

variable {d d' : ℕ} {O : Set (Eu d)} {p : ℝ≥0∞}

/-! ### Linear operations on Sobolev functions -/

lemma halfTr_add (σ : Eu d → Matrix (Fin d) (Fin d') ℝ) (x : Eu d)
    (H H' : Matrix (Fin d) (Fin d) ℝ) : halfTr σ x (H + H') = halfTr σ x H + halfTr σ x H' := by
  simp only [halfTr, Matrix.trace_add, mul_add]

lemma halfTr_smul (σ : Eu d → Matrix (Fin d) (Fin d') ℝ) (x : Eu d) (r : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : halfTr σ x (r • H) = r * halfTr σ x H := by
  simp only [halfTr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

section test

variable {φ : Eu d → ℝ}

lemma integrable_mul_test {u : O → ℝ} (hu : Integrable u (leb O)) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun x : O ↦ u x * φ x) (leb O) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  exact hu.mul_bdd (c := C) (hφ.comp continuous_subtypeVal).aestronglyMeasurable
    (.of_forall fun x ↦ hC x)

lemma integrable_mul_fderiv {u : O → ℝ} (hu : Integrable u (leb O)) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Eu d) :
    Integrable (fun x : O ↦ u x * fderiv ℝ φ x v) (leb O) :=
  integrable_mul_test hu ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ v)

end test

lemma HasWeakPartial.add {i : Fin d} {u v u' v' : O → ℝ} (h : HasWeakPartial O i u v)
    (h' : HasWeakPartial O i u' v') (hu : Integrable u (leb O)) (hv : Integrable v (leb O))
    (hu' : Integrable u' (leb O)) (hv' : Integrable v' (leb O)) :
    HasWeakPartial O i (fun x ↦ u x + u' x) fun x ↦ v x + v' x := by
  intro φ hφ hc hs
  simp only [add_mul]
  rw [integral_add (integrable_mul_fderiv hu hφ hc _) (integrable_mul_fderiv hu' hφ hc _),
    integral_add (integrable_mul_test hv hφ.continuous hc)
      (integrable_mul_test hv' hφ.continuous hc), h φ hφ hc hs, h' φ hφ hc hs, neg_add]

lemma HasWeakPartial.const_mul {i : Fin d} {u v : O → ℝ} (h : HasWeakPartial O i u v) (r : ℝ) :
    HasWeakPartial O i (fun x ↦ r * u x) fun x ↦ r * v x := by
  intro φ hφ hc hs
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h φ hφ hc hs, mul_neg]

variable [hO : Fact (Bornology.IsBounded O)]

lemma integrable_of_continuous {u : closure O → ℝ} (hu : Continuous u) :
    Integrable (fun x ↦ u (incl O x)) (leb O) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact .of_bound (hu.comp (continuous_incl O)).aestronglyMeasurable C
    (.of_forall fun x ↦ hC _ (mem_univ _))

omit hO in
lemma continuous_coord (w : C(closure O, Eu d)) (i : Fin d) : Continuous fun x ↦ w x i :=
  (EuclideanSpace.proj i : Eu d →L[ℝ] ℝ).continuous.comp w.continuous

section W2p

variable [hp : Fact (1 ≤ p)] {w w' : Jet O} {D2 D2' : O → Matrix (Fin d) (Fin d) ℝ}

lemma IsW2p.integrable (h : IsW2p p w D2) (i j : Fin d) :
    Integrable (fun x ↦ D2 x i j) (leb O) := (h.memLp i j).integrable hp.out

lemma IsW2p.add (h : IsW2p p w D2) (h' : IsW2p p w' D2') : IsW2p p (w + w') (D2 + D2') where
  grad i := (h.grad i).add (h'.grad i) (integrable_of_continuous w.1.continuous)
    (integrable_of_continuous (continuous_coord w.2 i))
    (integrable_of_continuous w'.1.continuous) (integrable_of_continuous (continuous_coord w'.2 i))
  hess i j := (h.hess i j).add (h'.hess i j) (integrable_of_continuous (continuous_coord w.2 i))
    (h.integrable i j) (integrable_of_continuous (continuous_coord w'.2 i)) (h'.integrable i j)
  memLp i j := (h.memLp i j).add (h'.memLp i j)

omit hO hp in
lemma IsW2p.smul (h : IsW2p p w D2) (r : ℝ) : IsW2p p (r • w) (r • D2) where
  grad i := (h.grad i).const_mul r
  hess i j := (h.hess i j).const_mul r
  memLp i j := (h.memLp i j).const_mul r

omit hO hp in
lemma isW2p_zero : IsW2p p (0 : Jet O) 0 where
  grad i := fun φ _ _ _ ↦ by simp
  hess i j := fun φ _ _ _ ↦ by simp
  memLp i j := by simp

end W2p

omit hO in
/-- `½ tr(σσᵀ H) ∈ L^p` for bounded measurable `σ` and `H ∈ L^p`. -/
lemma memLp_halfTr {σ : Eu d → Matrix (Fin d) (Fin d') ℝ} (hσ : Continuous σ) {Λ : ℝ}
    (hΛ : ∀ x i j, |σ x i j| ≤ Λ) {D2 : O → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j, MemLp (fun x ↦ D2 x i j) p (leb O)) :
    MemLp (fun x : O ↦ halfTr σ x (D2 x)) p (leb O) := by
  have h1 : (fun x : O ↦ halfTr σ x (D2 x))
      = fun x : O ↦ 1 / 2 * ∑ i, ∑ j, (∑ k, σ x i k * σ x j k) * D2 x j i := by
    ext x; simp [halfTr, Matrix.trace, Matrix.mul_apply]
  have hσ' : ∀ i j, Continuous fun x : O ↦ σ x i j := fun i j ↦
    (hσ.comp continuous_subtypeVal).matrix_elem i j
  rw [h1]
  suffices H : ∀ i j, MemLp (fun x : O ↦ (∑ k, σ x i k * σ x j k) * D2 x j i) p (leb O) from
    MemLp.const_mul (memLp_finsetSum Finset.univ
      (f := fun i (x : O) ↦ ∑ j, (∑ k, σ x i k * σ x j k) * D2 x j i) fun i _ ↦
        memLp_finsetSum Finset.univ (f := fun j (x : O) ↦ (∑ k, σ x i k * σ x j k) * D2 x j i)
          fun j _ ↦ H i j) _
  intro i j
  have hb : ∀ x : O, ‖∑ k, σ x i k * σ x j k‖ ≤ ∑ _ : Fin d', Λ * Λ := fun x ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (hΛ _ _ _) (hΛ _ _ _) (norm_nonneg _) ((abs_nonneg _).trans (hΛ x i k)))
  have hm : MemLp (fun x : O ↦ ∑ k, σ x i k * σ x j k) ∞ (leb O) :=
    memLp_top_of_bound (Continuous.aestronglyMeasurable
      (continuous_finsetSum _ fun k _ ↦ (hσ' i k).mul (hσ' j k))) _ (.of_forall hb)
  exact MemLp.mul (r := p) hm (h j i)

/-- The pairs `(h, u)` with `u ∈ W^{2,p}(O)`, `½ tr(σσᵀ D²u) + h = 0` a.e. in `O` and `u = 0` on
`∂O`. -/
def dirichletDom (O : Set (Eu d)) [Fact (Bornology.IsBounded O)]
    (σ : Eu d → Matrix (Fin d) (Fin d') ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp ℝ p (leb O) × Jet O) where
  carrier := {y | (∃ D2, IsW2p p y.2 D2 ∧ ∀ᵐ x : O ∂leb O, halfTr σ x (D2 x) + y.1 x = 0) ∧
    ∀ x : closure O, (x : Eu d) ∈ frontier O → y.2.1 x = 0}
  add_mem' := by
    rintro ⟨h, w⟩ ⟨h', w'⟩ ⟨⟨D2, hw, hh⟩, h0⟩ ⟨⟨D2', hw', hh'⟩, h0'⟩
    refine ⟨⟨D2 + D2', hw.add hw', ?_⟩, fun x hx ↦ ?_⟩
    · filter_upwards [hh, hh', Lp.coeFn_add h h'] with x h1 h2 h3
      rw [Prod.fst_add, h3, Pi.add_apply, Pi.add_apply, halfTr_add]
      linarith
    · change w.1 x + w'.1 x = 0
      rw [h0 x hx, h0' x hx, add_zero]
  zero_mem' := by
    refine ⟨⟨0, isW2p_zero, ?_⟩, fun x _ ↦ rfl⟩
    filter_upwards [Lp.coeFn_zero ℝ p (leb O)] with x h1
    rw [Prod.fst_zero, h1]; simp [halfTr]
  smul_mem' := by
    rintro r ⟨h, w⟩ ⟨⟨D2, hw, hh⟩, h0⟩
    refine ⟨⟨r • D2, hw.smul r, ?_⟩, fun x hx ↦ ?_⟩
    · filter_upwards [hh, Lp.coeFn_smul r h] with x h1 h2
      rw [Prod.smul_fst, h2, Pi.smul_apply, Pi.smul_apply, halfTr_smul, smul_eq_mul, ← mul_add, h1,
        mul_zero]
    · change r * w.1 x = 0
      rw [h0 x hx, mul_zero]

/-! ### The model -/

namespace ControlProblem

variable {A : Type*} [MeasurableSpace A] (D : ControlProblem d d' A)

instance : Fact (1 ≤ D.p) := ⟨one_le_two.trans D.two_le_p⟩

/-- `f` on `O × A` -/
def fB : Bb (D.O × A) := .mk (fun y ↦ D.f (y.1, y.2))
  ⟨D.measurable_f.comp (by fun_prop), D.bounded_f.imp fun _ h y ↦ h _⟩

@[simp] lemma fB_apply (y : D.O × A) : D.fB y = D.f (y.1, y.2) := rfl

/-- `u ↦ u|_O` -/
def evB : Jet D.O →L[ℝ] Bb D.O :=
  LinearMap.mkContinuous
    { toFun w := .mk (fun x ↦ w.1 (incl D.O x))
        ⟨(w.1.continuous.comp (continuous_incl D.O)).measurable, ‖w.1‖, fun x ↦ w.1.norm_coe_le_norm _⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun w ↦ by
      rw [one_mul]
      exact Bb.norm_le (norm_nonneg w) fun x ↦ (w.1.norm_coe_le_norm _).trans (norm_fst_le w)

@[simp] lemma evB_apply (w : Jet D.O) (x : D.O) : D.evB w x = w.1 (incl D.O x) := rfl

lemma isBdd_ℓ (w : Jet D.O) : IsBdd fun y : D.O × A ↦
    ⟪D.b (y.1, y.2), w.2 (incl D.O y.1)⟫ - D.c (y.1, y.2) * w.1 (incl D.O y.1) := by
  obtain ⟨B, hB⟩ := D.bounded_b
  obtain ⟨Λ, hΛ⟩ := D.bounded_c
  have h1 : Measurable fun y : D.O × A ↦ D.b (y.1, y.2) := D.measurable_b.comp (by fun_prop)
  have h2 : Measurable fun y : D.O × A ↦ D.c (y.1, y.2) := D.measurable_c.comp (by fun_prop)
  have h3 : Measurable fun y : D.O × A ↦ w.2 (incl D.O y.1) :=
    (w.2.continuous.comp (continuous_incl D.O)).measurable.comp measurable_fst
  have h4 : Measurable fun y : D.O × A ↦ w.1 (incl D.O y.1) :=
    (w.1.continuous.comp (continuous_incl D.O)).measurable.comp measurable_fst
  refine ⟨(h1.inner h3).sub (h2.mul h4), B * ‖w.2‖ + Λ * ‖w.1‖, fun y ↦ ?_⟩
  refine (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_) ?_)
  · exact mul_le_mul (hB _) (w.2.norm_coe_le_norm _) (norm_nonneg _)
      ((norm_nonneg _).trans (hB (y.1, y.2)))
  · rw [abs_mul, abs_of_nonneg (D.nonneg_c _)]
    exact mul_le_mul (hΛ _) (w.1.norm_coe_le_norm _) (abs_nonneg _)
      ((D.nonneg_c _).trans (hΛ (y.1, y.2)))

/-- `(u, Du) ↦ b·Du - c u`, the operator `\bar L` of the paper. -/
def ℓB : Jet D.O →L[ℝ] Bb (D.O × A) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun w := .mk _ (D.isBdd_ℓ w)
      map_add' w w' := Bb.ext fun y ↦ by
        change ⟪_, w.2 _ + w'.2 _⟫ - _ * (w.1 _ + w'.1 _) = (⟪_, w.2 _⟫ - _) + (⟪_, w'.2 _⟫ - _)
        rw [inner_add_right]; ring
      map_smul' r w := Bb.ext fun y ↦ by
        change ⟪_, r • w.2 _⟫ - _ * (r * w.1 _) = r * (⟪_, w.2 _⟫ - _)
        rw [inner_smul_right]; ring } (by
    obtain ⟨B, hB⟩ := D.bounded_b
    obtain ⟨Λ, hΛ⟩ := D.bounded_c
    refine ⟨max B 0 + max Λ 0, fun w ↦ Bb.norm_le (by positivity) fun y ↦ ?_⟩
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_) ?_)
    · exact mul_le_mul ((hB _).trans (le_max_left _ _))
        ((w.2.norm_coe_le_norm _).trans (norm_snd_le w)) (norm_nonneg _) (le_max_right _ _)
    · rw [abs_mul, abs_of_nonneg (D.nonneg_c _)]
      exact mul_le_mul ((hΛ _).trans (le_max_left _ _))
        ((w.1.norm_coe_le_norm _).trans (norm_fst_le w)) (abs_nonneg _) (le_max_right _ _))

@[simp] lemma ℓB_apply (w : Jet D.O) (y : D.O × A) : D.ℓB w y
    = ⟪D.b (y.1, y.2), w.2 (incl D.O y.1)⟫ - D.c (y.1, y.2) * w.1 (incl D.O y.1) := rfl

/-- The averaged drift `∫ b(x, a) κ(da | x)`. -/
def drift (κ : Kernel D.O A) (x : D.O) : Eu d := ∫ a, D.b (x, a) ∂κ x

/-- The averaged discount factor `∫ c(x, a) κ(da | x)`. -/
def discount (κ : Kernel D.O A) (x : D.O) : ℝ := ∫ a, D.c (x, a) ∂κ x

section coeffs

variable (κ : Kernel D.O A) [IsMarkovKernel κ]

lemma measurable_drift : Measurable (D.drift κ) :=
  (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    (f := fun y : D.O × A ↦ D.b (y.1, y.2))
    (D.measurable_b.comp (by fun_prop)).stronglyMeasurable).measurable

lemma measurable_discount : Measurable (D.discount κ) :=
  (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    (f := fun y : D.O × A ↦ D.c (y.1, y.2))
    (D.measurable_c.comp (by fun_prop)).stronglyMeasurable).measurable

/-- A common bound for the averaged coefficients of all policies. -/
lemma exists_bound_coeffs : ∃ Λ : ℝ, ∀ (κ : Kernel D.O A) [IsMarkovKernel κ],
    (∀ x, ‖D.drift κ x‖ ≤ Λ) ∧ ∀ x, 0 ≤ D.discount κ x ∧ D.discount κ x ≤ Λ := by
  obtain ⟨B, hB⟩ := D.bounded_b
  obtain ⟨Λ, hΛ⟩ := D.bounded_c
  refine ⟨max B Λ, fun κ hκ ↦ ⟨fun x ↦ ?_, fun x ↦ ⟨integral_nonneg fun a ↦ D.nonneg_c _, ?_⟩⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    refine (norm_integral_le_of_norm_le_const (μ := κ x) (f := fun a ↦ D.b (x, a))
      (.of_forall fun a ↦ hB _)).trans (by simp)
  · refine le_trans (le_of_abs_le ?_) (le_max_right _ _)
    exact abs_integral_le_of_bdd fun a ↦ by rw [abs_of_nonneg (D.nonneg_c _)]; exact hΛ _

lemma avg_ℓB (w : Jet D.O) (x : D.O) : avg κ (D.ℓB w) x
    = ⟪D.drift κ x, w.2 (incl D.O x)⟫ - D.discount κ x * w.1 (incl D.O x) := by
  obtain ⟨B, hB⟩ := D.bounded_b
  obtain ⟨Λ, hΛ⟩ := D.bounded_c
  have h1 : Integrable (fun a ↦ D.b (x, a)) (κ x) :=
    .of_bound (D.measurable_b.comp (by fun_prop)).aestronglyMeasurable B (.of_forall fun a ↦ hB _)
  have h2 : Integrable (fun a ↦ D.c (x, a)) (κ x) :=
    .of_bound (D.measurable_c.comp (by fun_prop)).aestronglyMeasurable Λ (.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (D.nonneg_c _)]; exact hΛ _)
  simp only [avg_apply, ℓB_apply]
  rw [integral_sub (h1.inner_const _) (h2.mul_const _), integral_mul_const, drift, discount,
    real_inner_comm, ← integral_inner h1]
  simp only [real_inner_comm]

/-- The abstract equation is the Dirichlet problem for the averaged coefficients. -/
lemma mem_dom_iff (h : Lp ℝ D.p (leb D.O)) (w : Jet D.O) :
    (h + Bb.toLp D.p (leb D.O) (avg κ (D.ℓB w)), w) ∈ dirichletDom D.O D.σ D.p ↔
      IsDirichletSol D.O D.σ D.p (D.drift κ) (D.discount κ) h w := by
  refine and_congr_left' (exists_congr fun D2 ↦ and_congr_right' ?_)
  have h1 : ∀ᵐ x ∂leb D.O, (h + Bb.toLp D.p (leb D.O) (avg κ (D.ℓB w)) : Lp ℝ D.p (leb D.O)) x
      = h x + (⟪D.drift κ x, w.2 (incl D.O x)⟫ - D.discount κ x * w.1 (incl D.O x)) := by
    filter_upwards [Lp.coeFn_add h (Bb.toLp D.p (leb D.O) (avg κ (D.ℓB w))),
      Bb.coeFn_toLp D.p (leb D.O) (avg κ (D.ℓB w))] with x h2 h3
    rw [h2, Pi.add_apply, h3, avg_ℓB]
  constructor <;> intro h2 <;> filter_upwards [h1, h2] with x h3 h4
  · rw [h3] at h4; linarith
  · rw [h3]; linarith

end coeffs

variable {D} (hE : EllipticTheory D.O D.σ D.p)

include hE in
lemma exists_constant : ∃ C ≥ 0, ∀ (κ : Kernel D.O A) [IsMarkovKernel κ] (h : Lp ℝ D.p (leb D.O))
    (w : Jet D.O), IsDirichletSol D.O D.σ D.p (D.drift κ) (D.discount κ) h w →
      ‖w‖ ≤ C * ‖h‖ := by
  obtain ⟨Λ, hΛ⟩ := D.exists_bound_coeffs
  obtain ⟨C, hC⟩ := hE.estimate Λ
  refine ⟨max C 0, le_max_right _ _, fun κ hκ h w hw ↦ ?_⟩
  refine (hC _ _ (D.measurable_drift κ) (D.measurable_discount κ) (hΛ κ).1 (hΛ κ).2 h w hw).trans ?_
  gcongr
  exact le_max_left _ _

variable (D)

/-- `½ tr(σσᵀ D²g) ∈ L^p(O)` -/
lemma memLp_g : MemLp (fun x : D.O ↦ -halfTr D.σ x (D.D2g x)) D.p (leb D.O) :=
  let ⟨_, hΛ⟩ := D.bounded_σ
  (memLp_halfTr D.continuous_σ hΛ D.isW2p_g.memLp).neg

variable {D}

/-- The abstract exit time model of the control problem. -/
def model : ExitModel D.O A (Jet D.O) where
  ν := leb D.O
  p := D.p
  μ := D.μ
  ev := D.evB
  ℓ := D.ℓB
  f := D.fB
  dom := dirichletDom D.O D.σ D.p
  g := (D.memLp_g.toLp _, D.g)
  C := (exists_constant hE).choose
  C_nonneg := (exists_constant hE).choose_spec.1
  exists_sol κ hκ h := by
    obtain ⟨Λ, hΛ⟩ := D.exists_bound_coeffs
    simp only [mem_dom_iff]
    exact hE.exists_sol Λ _ _ (D.measurable_drift κ) (D.measurable_discount κ) (hΛ κ).1 (hΛ κ).2 h
  bound κ hκ h w hw :=
    (exists_constant hE).choose_spec.2 κ h w ((D.mem_dom_iff κ h w).1 hw)
  nonneg κ hκ h w hw h0 x := by
    obtain ⟨Λ, hΛ⟩ := D.exists_bound_coeffs
    exact hE.nonneg Λ _ _ (D.measurable_drift κ) (D.measurable_discount κ) (hΛ κ).1 (hΛ κ).2 h w
      ((D.mem_dom_iff κ h w).1 hw) h0 x

/-- The meaning of the abstract equation: `u ∈ W^{2,p}(O)`, `½ tr(σσᵀ D²u) + m = 0` almost
everywhere in `O`, and `u = g` on `∂O`. -/
theorem solves_iff (m : Bb D.O) (u : Jet D.O) :
    (model hE).Solves (Bb.toLp D.p (leb D.O) m) u ↔
      (∃ D2, IsW2p D.p u D2 ∧ ∀ᵐ x : D.O ∂leb D.O, halfTr D.σ x (D2 x) + m x = 0) ∧
        ∀ x : closure D.O, (x : Eu d) ∈ frontier D.O → u.1 x = D.g.1 x := by
  have hg := D.memLp_g.coeFn_toLp
  have hm := Bb.coeFn_toLp D.p (leb D.O) m
  have hsub := Lp.coeFn_sub (Bb.toLp D.p (leb D.O) m) (D.memLp_g.toLp _)
  constructor
  · rintro ⟨⟨D2, hw, hh⟩, h0⟩
    refine ⟨⟨D2 + D.D2g, ?_, ?_⟩, fun x hx ↦ sub_eq_zero.1 (h0 x hx)⟩
    · have := hw.add D.isW2p_g
      convert this using 1
      exact (sub_add_cancel u D.g).symm
    · have hh' : ∀ᵐ x : D.O ∂leb D.O, halfTr D.σ x (D2 x)
          + (Bb.toLp D.p (leb D.O) m - D.memLp_g.toLp _ : Lp ℝ D.p (leb D.O)) x = 0 := hh
      filter_upwards [hh', hg, hm, hsub] with x h1 h2 h3 h4
      rw [h4, Pi.sub_apply, h2, h3] at h1
      rw [Pi.add_apply, halfTr_add]; linarith
  · rintro ⟨⟨D2, hw, hh⟩, h0⟩
    refine ⟨⟨D2 + (-1 : ℝ) • D.D2g, ?_, ?_⟩, fun x hx ↦ sub_eq_zero.2 (h0 x hx)⟩
    · have := hw.add (D.isW2p_g.smul (-1))
      convert this using 1
      exact (by module : u - D.g = u + (-1 : ℝ) • D.g)
    · change ∀ᵐ x : D.O ∂leb D.O, halfTr D.σ x ((D2 + (-1 : ℝ) • D.D2g) x)
          + (Bb.toLp D.p (leb D.O) m - D.memLp_g.toLp _ : Lp ℝ D.p (leb D.O)) x = 0
      filter_upwards [hh, hg, hm, hsub] with x h1 h2 h3 h4
      rw [h4, Pi.sub_apply, h2, h3, Pi.add_apply, Pi.smul_apply, halfTr_add, halfTr_smul]
      linarith

end ControlProblem

end EntropyAnnealing
