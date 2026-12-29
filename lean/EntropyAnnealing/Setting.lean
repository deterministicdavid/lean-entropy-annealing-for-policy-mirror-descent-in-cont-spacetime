module

public import EntropyAnnealing.Laplace

/-!
# The control problem

The data of the paper (Assumption 2.1), Sobolev functions, and the theorem on linear Dirichlet
problems on which the paper relies.

* `HasWeakPartial`, `Jet`, `IsW2p`: weak derivatives, the space `C¹(Ō)` as a space of pairs
  `(u, Du)`, and the space `W^{2,p}(O)` for `p > d`.
* `ControlProblem`: the coefficients and Assumption 2.1.
* `IsDirichletSol`: strong solutions of `½ tr(σσᵀ D²w) + β·Dw - γ w + h = 0`, `w = 0` on `∂O`.
* `EllipticTheory`: solvability, a priori estimate and maximum principle for these problems
  (Lemma A.1 and Gilbarg–Trudinger, Theorems 9.1 and 9.15 and Lemma 9.17). This is the *hypothesis*
  under which the results of the paper are proved. It is not an axiom, and it is not proved here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace EntropyAnnealing

/-- `ℝᵈ` -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d d' : ℕ}

/-! ### Sobolev functions -/

/-- Lebesgue measure on `O`. -/
def leb (O : Set (Eu d)) : Measure O := volume.comap Subtype.val

/-- `v` is the weak partial derivative `∂ᵢu` in the open set `O`. -/
def HasWeakPartial (O : Set (Eu d)) (i : Fin d) (u v : O → ℝ) : Prop :=
  ∀ φ : Eu d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∫ x : O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) ∂leb O = -∫ x : O, v x * φ x ∂leb O

/-- The inclusion `O ⊆ Ō`. -/
def incl (O : Set (Eu d)) : O → closure O := inclusion subset_closure

lemma continuous_incl (O : Set (Eu d)) : Continuous (incl O) := continuous_inclusion subset_closure

/-- Pairs of continuous functions on `Ō`, thought of as `(u, Du)`, with the norm of `C¹(Ō)`. -/
abbrev Jet (O : Set (Eu d)) := C(closure O, ℝ) × C(closure O, Eu d)

/-- `u ∈ W^{2,p}(O)`, where `w = (u, Du)` and `D2 = D²u`. For `p > d` the elements of `W^{2,p}(O)`
have a representative in `C¹(Ō)` by the Sobolev embedding theorem, and this representative is
used throughout. As `O` is bounded, `u, Du ∈ L^p(O)` need not be demanded. -/
structure IsW2p {O : Set (Eu d)} (p : ℝ≥0∞) (w : Jet O) (D2 : O → Matrix (Fin d) (Fin d) ℝ) :
    Prop where
  grad : ∀ i, HasWeakPartial O i (fun x ↦ w.1 (incl O x)) fun x ↦ w.2 (incl O x) i
  hess : ∀ i j, HasWeakPartial O j (fun x ↦ w.2 (incl O x) i) fun x ↦ D2 x i j
  memLp : ∀ i j, MemLp (fun x ↦ D2 x i j) p (leb O)

/-- `½ tr(σ(x) σ(x)ᵀ H)` -/
def halfTr (σ : Eu d → Matrix (Fin d) (Fin d') ℝ) (x : Eu d)
    (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  1 / 2 * (σ x * (σ x)ᵀ * H).trace

/-- `w = (u, Du)` is a solution in `W^{2,p}(O)` of `½ tr(σσᵀ D²u) + β·Du - γ u + h = 0` almost
everywhere in `O`, with `u = 0` on `∂O`. -/
def IsDirichletSol (O : Set (Eu d)) (σ : Eu d → Matrix (Fin d) (Fin d') ℝ) (p : ℝ≥0∞)
    (β : O → Eu d) (γ h : O → ℝ) (w : Jet O) : Prop :=
  (∃ D2, IsW2p p w D2 ∧ ∀ᵐ x : O ∂leb O, halfTr σ x (D2 x) + ⟪β x, w.2 (incl O x)⟫
    - γ x * w.1 (incl O x) + h x = 0) ∧ ∀ x : closure O, (x : Eu d) ∈ frontier O → w.1 x = 0

instance {O : Set (Eu d)} [hO : Fact (Bornology.IsBounded O)] : CompactSpace (closure O) :=
  isCompact_iff_compactSpace.1 hO.out.isCompact_closure

instance {O : Set (Eu d)} [hO : Fact (Bornology.IsBounded O)] : IsFiniteMeasure (leb O) := by
  by_cases h : Function.Injective (Subtype.val : O → Eu d) ∧
      ∀ s : Set O, MeasurableSet s → NullMeasurableSet (Subtype.val '' s) (volume : Measure (Eu d))
  · refine ⟨?_⟩
    rw [leb, Measure.comap_apply₀ _ _ h.1 h.2 nullMeasurableSet_univ]
    exact (measure_mono (by simp)).trans_lt hO.out.measure_lt_top
  · rw [leb, Measure.comap_undef h]; infer_instance

/-- **The theorem on linear Dirichlet problems** (Lemma A.1). For a bounded domain `O` with
boundary of class `C^{1,1}`, a continuous, bounded and uniformly elliptic `σσᵀ` and `p > d`, `p ≥ 2`,
these statements are Theorem 9.15 and Lemma 9.17 (existence and the `W^{2,p}` estimate, combined with the
embedding `W^{2,p}(O) ⊆ C¹(Ō)`) and Theorem 9.1 (maximum principle) in Gilbarg and Trudinger. The
coefficients `β` and `γ ≥ 0` are only bounded and measurable, and the constant depends on them only
through a bound `Λ`. The regularity of `∂O` is used in no other place. -/
structure EllipticTheory (O : Set (Eu d)) [Fact (Bornology.IsBounded O)]
    (σ : Eu d → Matrix (Fin d) (Fin d') ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop where
  exists_sol : ∀ (Λ : ℝ) (β : O → Eu d) (γ : O → ℝ), Measurable β → Measurable γ →
    (∀ x, ‖β x‖ ≤ Λ) → (∀ x, 0 ≤ γ x ∧ γ x ≤ Λ) → ∀ h : Lp ℝ p (leb O),
      ∃ w, IsDirichletSol O σ p β γ h w
  estimate : ∀ Λ : ℝ, ∃ C : ℝ, ∀ (β : O → Eu d) (γ : O → ℝ), Measurable β → Measurable γ →
    (∀ x, ‖β x‖ ≤ Λ) → (∀ x, 0 ≤ γ x ∧ γ x ≤ Λ) → ∀ (h : Lp ℝ p (leb O)) (w : Jet O),
      IsDirichletSol O σ p β γ h w → ‖w‖ ≤ C * ‖h‖
  nonneg : ∀ (Λ : ℝ) (β : O → Eu d) (γ : O → ℝ), Measurable β → Measurable γ →
    (∀ x, ‖β x‖ ≤ Λ) → (∀ x, 0 ≤ γ x ∧ γ x ≤ Λ) → ∀ (h : Lp ℝ p (leb O)) (w : Jet O),
      IsDirichletSol O σ p β γ h w → 0 ≤ h → ∀ x : O, 0 ≤ w.1 (incl O x)

/-! ### The control problem -/

/-- The data of the control problem and Assumption 2.1. The assumption that `∂O` is of class
`C^{1,1}` is not recorded here, as it is only used in `EllipticTheory`. -/
structure ControlProblem (d d' : ℕ) (A : Type*) [MeasurableSpace A] where
  /-- the domain -/
  O : Set (Eu d)
  isOpen_O : IsOpen O
  isConnected_O : IsConnected O
  [bounded_O : Fact (Bornology.IsBounded O)]
  /-- the drift -/
  b : Eu d × A → Eu d
  measurable_b : Measurable b
  bounded_b : ∃ Λ, ∀ y, ‖b y‖ ≤ Λ
  /-- the discount factor -/
  c : Eu d × A → ℝ
  measurable_c : Measurable c
  nonneg_c : ∀ y, 0 ≤ c y
  bounded_c : ∃ Λ, ∀ y, c y ≤ Λ
  /-- the running cost -/
  f : Eu d × A → ℝ
  measurable_f : Measurable f
  bounded_f : ∃ Λ, ∀ y, |f y| ≤ Λ
  /-- the diffusion coefficient -/
  σ : Eu d → Matrix (Fin d) (Fin d') ℝ
  continuous_σ : Continuous σ
  bounded_σ : ∃ Λ, ∀ x i j, |σ x i j| ≤ Λ
  elliptic : ∃ lam > 0, ∀ (x : Eu d) (u : Fin d → ℝ),
    lam * (u ⬝ᵥ u) ≤ ((σ x)ᵀ *ᵥ u) ⬝ᵥ ((σ x)ᵀ *ᵥ u)
  /-- the exponent `p*` -/
  p : ℝ≥0∞
  d_lt_p : (d : ℝ≥0∞) < p
  two_le_p : 2 ≤ p
  p_ne_top : p ≠ ⊤
  /-- the terminal cost, as a pair `(g, Dg)`, and its second derivatives -/
  g : Jet O
  /-- `D²g` -/
  D2g : O → Matrix (Fin d) (Fin d) ℝ
  isW2p_g : IsW2p p g D2g
  /-- the reference measure -/
  μ : Measure A
  [prob_μ : IsProbabilityMeasure μ]

attribute [instance] ControlProblem.bounded_O ControlProblem.prob_μ

end EntropyAnnealing
