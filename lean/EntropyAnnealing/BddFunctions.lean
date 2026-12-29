module

public import EntropyAnnealing.Gibbs

/-!
# Bounded measurable functions

* `IsBdd f`: `f` is measurable and bounded.
* `Bb X`: the Banach algebra of bounded measurable functions `X → ℝ` with the supremum norm,
  realised as a closed subalgebra of Mathlib's `ℓ^∞(X)`.
* `Bb.toLp`: the inclusion of `Bb X` into `L^p(ν)` for a finite measure `ν`.

This file adapts the file of the same name in the MIT-licensed project
https://github.com/deterministicdavid/lean-fisher-rao-grad-flow-for-ent-reg-MDPs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Real (exp log)
open scoped ENNReal

noncomputable section

namespace EntropyAnnealing

/-- `v ∈ B_b(X)`: `v` is measurable and bounded. -/
def IsBdd {X : Type*} [MeasurableSpace X] (v : X → ℝ) : Prop := Measurable v ∧ ∃ C, ∀ x, |v x| ≤ C

/-! ### Closure properties -/

namespace IsBdd

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] {u v : X → ℝ}

lemma const (r : ℝ) : IsBdd fun _ : X ↦ r := ⟨measurable_const, |r|, fun _ ↦ le_rfl⟩

lemma add (hu : IsBdd u) (hv : IsBdd v) : IsBdd fun x ↦ u x + v x := by
  obtain ⟨hum, C, hC⟩ := hu
  obtain ⟨hvm, D, hD⟩ := hv
  exact ⟨hum.add hvm, C + D, fun s ↦ (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩

lemma const_mul (hu : IsBdd u) (r : ℝ) : IsBdd fun x ↦ r * u x := by
  obtain ⟨hum, C, hC⟩ := hu
  exact ⟨hum.const_mul r, |r| * C, fun s ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg r)⟩

lemma sub (hu : IsBdd u) (hv : IsBdd v) : IsBdd fun x ↦ u x - v x := by
  simpa [sub_eq_add_neg] using hu.add (hv.const_mul (-1))

lemma comp {T : Type*} [MeasurableSpace T] (hu : IsBdd u) {g : T → X} (hg : Measurable g) :
    IsBdd fun t ↦ u (g t) :=
  ⟨hu.1.comp hg, hu.2.imp fun _ h t ↦ h (g t)⟩

lemma integrable (hu : IsBdd u) (ν : Measure X) [IsFiniteMeasure ν] : Integrable u ν :=
  let ⟨_, hC⟩ := hu.2
  integrable_of_bdd hu.1 hC

lemma section_right {f : X × A → ℝ} (hf : IsBdd f) (x : X) : IsBdd fun a ↦ f (x, a) :=
  hf.comp (by fun_prop : Measurable fun a ↦ (x, a))

lemma integral_kernel {f : X × A → ℝ} (hf : IsBdd f) (κ : Kernel X A) [IsMarkovKernel κ] :
    IsBdd fun x ↦ ∫ a, f (x, a) ∂κ x :=
  let ⟨C, hC⟩ := hf.2
  ⟨(hf.1.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable, C,
    fun _ ↦ abs_integral_le_of_bdd fun _ ↦ hC _⟩

lemma log_integral_exp {f : X × A → ℝ} (hf : IsBdd f) (μ : Measure A) [IsProbabilityMeasure μ] :
    IsBdd fun x ↦ log (∫ a, exp (f (x, a)) ∂μ) := by
  obtain ⟨hm, C, hC⟩ := hf
  have h : Measurable fun x ↦ ∫ a, exp (f (x, a)) ∂μ :=
    (StronglyMeasurable.integral_prod_right' (f := fun x : X × A ↦ exp (f x))
      (by fun_prop : Measurable _).stronglyMeasurable).measurable
  exact ⟨h.log, C, fun x ↦ abs_log_integral_exp_le (by fun_prop) fun a ↦ hC _⟩

end IsBdd

/-! ### The Banach algebra `B_b(X)` -/

/-- The measurable elements of `ℓ^∞(X)`. -/
def bbSubalgebra (X : Type*) [MeasurableSpace X] : Subalgebra ℝ (lp (fun _ : X ↦ ℝ) ∞) where
  carrier := {f | Measurable (f : X → ℝ)}
  add_mem' hf hg := by simpa using Measurable.add hf hg
  mul_mem' hf hg := by simpa using Measurable.mul hf hg
  algebraMap_mem' r := by
    have : ((algebraMap ℝ (lp (fun _ : X ↦ ℝ) ∞) r : lp (fun _ : X ↦ ℝ) ∞) : X → ℝ)
        = fun _ ↦ r := by
      ext x; simp [Algebra.algebraMap_eq_smul_one]
    simp [this]

/-- The space `B_b(X)` of bounded measurable functions with the supremum norm. -/
def Bb (X : Type*) [MeasurableSpace X] : Type _ := bbSubalgebra X

namespace Bb

variable {X : Type*} [MeasurableSpace X]

instance : NormedCommRing (Bb X) := inferInstanceAs (NormedCommRing (bbSubalgebra X))

instance : NormedAlgebra ℝ (Bb X) := inferInstanceAs (NormedAlgebra ℝ (bbSubalgebra X))

instance : CompleteSpace (Bb X) := by
  refine IsClosed.completeSpace_coe (s := (bbSubalgebra X : Set (lp (fun _ : X ↦ ℝ) ∞))) (hs := ?_)
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  obtain ⟨F, hF, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun s ↦ ?_)
  exact ((lp.evalCLM ℝ (fun _ : X ↦ ℝ) ∞ s).continuous.tendsto f).comp hlim

instance : FunLike (Bb X) X ℝ where
  coe f := (f.1 : X → ℝ)
  coe_injective _ _ h := Subtype.ext (lp.ext h)

@[ext] lemma ext {f g : Bb X} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] lemma add_apply (f g : Bb X) (x : X) : (f + g) x = f x + g x := rfl
@[simp] lemma sub_apply (f g : Bb X) (x : X) : (f - g) x = f x - g x := rfl
@[simp] lemma neg_apply (f : Bb X) (x : X) : (-f) x = -f x := rfl
@[simp] lemma smul_apply (r : ℝ) (f : Bb X) (x : X) : (r • f) x = r * f x := rfl
@[simp] lemma mul_apply (f g : Bb X) (x : X) : (f * g) x = f x * g x := rfl
@[simp] lemma zero_apply (x : X) : (0 : Bb X) x = 0 := rfl

lemma abs_apply_le (f : Bb X) (x : X) : |f x| ≤ ‖f‖ := lp.norm_apply_le_norm (by simp) f.1 x

lemma apply_le (f : Bb X) (x : X) : f x ≤ ‖f‖ := le_of_abs_le (f.abs_apply_le x)

lemma norm_le {f : Bb X} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C) : ‖f‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

lemma isBdd (f : Bb X) : IsBdd f := ⟨f.2, ‖f‖, f.abs_apply_le⟩

@[fun_prop] lemma measurable (f : Bb X) : Measurable f := f.2

/-- A bounded measurable function as an element of `B_b(X)`. -/
def mk (f : X → ℝ) (hf : IsBdd f) : Bb X :=
  ⟨⟨f, memℓp_infty_iff.2 (by
    obtain ⟨C, hC⟩ := hf.2; exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩)⟩, hf.1⟩

@[simp] lemma mk_apply (f : X → ℝ) (hf : IsBdd f) (x : X) : mk f hf x = f x := rfl

/-- The constant functions. -/
def const (X : Type*) [MeasurableSpace X] (r : ℝ) : Bb X := mk (fun _ ↦ r) (.const r)

@[simp] lemma const_apply (r : ℝ) (x : X) : const X r x = r := rfl

lemma norm_const_le (r : ℝ) : ‖const X r‖ ≤ |r| := norm_le (abs_nonneg r) fun _ ↦ le_rfl

/-- Evaluation at a point is a continuous linear functional. -/
def evalCLM (x : X) : Bb X →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun f := f x, map_add' _ _ := rfl, map_smul' _ _ := rfl } 1
    fun f ↦ by rw [one_mul]; exact f.abs_apply_le x

@[simp] lemma evalCLM_apply (x : X) (f : Bb X) : evalCLM x f = f x := rfl

/-! ### Inclusion into `L^p` -/

section Lp

variable (p : ℝ≥0∞) (ν : Measure X) [IsFiniteMeasure ν]

lemma memLp (f : Bb X) : MemLp f p ν :=
  .of_bound f.measurable.aestronglyMeasurable ‖f‖ (.of_forall f.abs_apply_le)

variable [Fact (1 ≤ p)]

/-- The inclusion `B_b(X) → L^p(ν)`. -/
def toLp : Bb X →L[ℝ] Lp ℝ p ν :=
  LinearMap.mkContinuous
    { toFun f := (f.memLp p ν).toLp f
      map_add' f g := (f.memLp p ν).toLp_add (g.memLp p ν)
      map_smul' r f := (f.memLp p ν).toLp_const_smul r }
    (ν.real Set.univ ^ p.toReal⁻¹) fun f ↦ by
      refine (Lp.norm_le_of_ae_bound (C := ‖f‖) (norm_nonneg f) ?_)
      filter_upwards [(f.memLp p ν).coeFn_toLp] with x hx
      exact (congrArg norm hx).trans_le (f.abs_apply_le x)

lemma coeFn_toLp (f : Bb X) : toLp p ν f =ᵐ[ν] f := (f.memLp p ν).coeFn_toLp

lemma toLp_eq_iff (f g : Bb X) : toLp p ν f = toLp p ν g ↔ f =ᵐ[ν] g :=
  MemLp.toLp_eq_toLp_iff (f.memLp p ν) (g.memLp p ν)

lemma norm_toLp (f : Bb X) : ‖toLp p ν f‖ = (eLpNorm f p ν).toReal :=
  Lp.norm_toLp _ (f.memLp p ν)

lemma toLp_nonneg {f : Bb X} (hf : ∀ x, 0 ≤ f x) : 0 ≤ toLp p ν f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_toLp p ν f] with x hx
  simpa [hx] using hf x

end Lp

end Bb

end EntropyAnnealing
