module

public import EntropyAnnealing.Analytic
public import EntropyAnnealing.ExitTime

/-!
# Weak solutions and the expected cost

* `WeakSolution σ β x`: weak solutions of `dX = β(X) dt + σ(X) dW`, `X₀ = x`, as solutions of the
  martingale problem of Stroock and Varadhan. No stochastic integral is needed.
* `WeakSolution.disc`, `occ`, `locc`, `term`: the discount factor `Γ`, the expected discounted
  running costs `𝔼 ∫₀^τ Γ_t r(X_t) dt` for bounded and for nonnegative `r`, and `𝔼 Γ_τ u(X_τ)`.
* `ControlProblem.cost`: the value function (14) as an expectation, with values in `(-∞, ∞]`.
* `ControlProblem.ItoKrylov`: existence of weak solutions, `𝔼 τ < ∞`, and Itô's formula for functions
  in `W^{2,p}(O)`. This is the second *hypothesis* under which the results are proved.
* `ControlProblem.cost_eq`: the expected cost equals the solution of the PDE (Proposition 2.2).
  In particular it is the same for all weak solutions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open Real (exp)
open scoped ENNReal NNReal ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace EntropyAnnealing

variable {d d' : ℕ}

/-! ### Weak solutions -/

/-- The Hessian matrix of a smooth function. -/
def hessian (φ : Eu d → ℝ) (x : Eu d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The generator `½ tr(σσᵀ D²φ) + β·Dφ`. -/
def generator (σ : Eu d → Matrix (Fin d) (Fin d') ℝ) (β : Eu d → Eu d) (φ : Eu d → ℝ)
    (x : Eu d) : ℝ := halfTr σ x (hessian φ x) + fderiv ℝ φ x (β x)

/-- A weak solution of `dX = β(X) dt + σ(X) dW`, `X₀ = x`: a continuous adapted process on some
filtered probability space such that `φ(X_t) - ∫₀ᵗ (½ tr(σσᵀ D²φ) + β·Dφ)(X_s) ds` is a martingale
for all smooth `φ` with compact support. -/
structure WeakSolution (σ : Eu d → Matrix (Fin d) (Fin d') ℝ) (β : Eu d → Eu d) (x : Eu d) where
  /-- the sample space -/
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  /-- the probability measure -/
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  /-- the filtration -/
  𝓕 : Filtration ℝ≥0 mΩ
  /-- the state process -/
  X : ℝ≥0 → Ω → Eu d
  adapted : StronglyAdapted 𝓕 X
  continuous_path : ∀ w, Continuous fun t ↦ X t w
  init : ∀ᵐ w ∂P, X 0 w = x
  martingale : ∀ φ : Eu d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Martingale (fun t w ↦ φ (X t w) - ∫ s in Iic t, generator σ β φ (X s w) ∂dt) 𝓕 P

attribute [instance] WeakSolution.mΩ WeakSolution.prob

/-- The values of `u` on `Ō`, extended by `0`. -/
def Jet.ext {O : Set (Eu d)} (u : Jet O) (y : Eu d) : ℝ :=
  open Classical in if h : y ∈ closure O then u.1 ⟨y, h⟩ else 0

namespace WeakSolution

variable {σ : Eu d → Matrix (Fin d) (Fin d') ℝ} {β : Eu d → Eu d} {x : Eu d}
  (S : WeakSolution σ β x) (O : Set (Eu d)) (γ : Eu d → ℝ)

/-- The first exit time `τ` from `O`. -/
def exit (w : S.Ω) : ℝ≥0∞ := exitTime S.X O w

/-- The discount factor `Γ_t = exp (-∫₀ᵗ γ(X_s) ds)`. -/
def disc (t : ℝ≥0) (w : S.Ω) : ℝ := exp (-∫ s in Iic t, γ (S.X s w) ∂dt)

/-- `𝔼 ∫₀^τ Γ_t r(X_t) dt` for bounded `r`. -/
def occ (r : Eu d → ℝ) : ℝ :=
  ∫ w, ∫ t in {t : ℝ≥0 | (t : ℝ≥0∞) < S.exit O w}, S.disc γ t w * r (S.X t w) ∂dt ∂S.P

/-- `𝔼 ∫₀^τ Γ_t r(X_t) dt` for `r` with values in `[0, ∞]`. -/
def locc (r : Eu d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ t in {t : ℝ≥0 | (t : ℝ≥0∞) < S.exit O w},
    ENNReal.ofReal (S.disc γ t w) * r (S.X t w) ∂dt ∂S.P

/-- `𝔼 Γ_τ u(X_τ)`. -/
def term {O : Set (Eu d)} (u : Jet O) : ℝ :=
  ∫ w, S.disc γ (S.exit O w).toNNReal w * u.ext (S.X (S.exit O w).toNNReal w) ∂S.P

variable {O γ}

lemma measurable_X (t : ℝ≥0) : Measurable (S.X t) :=
  ((S.adapted t).mono (S.𝓕.le t)).measurable

lemma measurable_uncurry : Measurable (Function.uncurry S.X) :=
  measurable_uncurry_of_continuous_of_measurable S.continuous_path S.measurable_X

lemma measurable_disc (hγ : Measurable γ) : Measurable fun y : ℝ≥0 × S.Ω ↦ S.disc γ y.1 y.2 := by
  have h1 : Measurable fun z : (ℝ≥0 × S.Ω) × ℝ≥0 ↦
      ({s | s ≤ z.1.1} : Set ℝ≥0).indicator (fun s ↦ γ (S.X s z.1.2)) z.2 := by
    have : (fun z : (ℝ≥0 × S.Ω) × ℝ≥0 ↦
        ({s | s ≤ z.1.1} : Set ℝ≥0).indicator (fun s ↦ γ (S.X s z.1.2)) z.2)
        = {z : (ℝ≥0 × S.Ω) × ℝ≥0 | z.2 ≤ z.1.1}.indicator fun z ↦ γ (S.X z.2 z.1.2) := by
      ext z; simp [indicator]
    rw [this]
    exact (hγ.comp (S.measurable_uncurry.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).indicator
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have h2 := (StronglyMeasurable.integral_prod_right' (ν := dt) h1.stronglyMeasurable).measurable
  have h3 : (fun y : ℝ≥0 × S.Ω ↦ S.disc γ y.1 y.2) = fun y ↦ exp (-∫ s,
      ({s | s ≤ y.1} : Set ℝ≥0).indicator (fun s ↦ γ (S.X s y.2)) s ∂dt) := by
    ext y; exact congrArg (fun r ↦ exp (-r)) (integral_indicator measurableSet_Iic).symm
  rw [h3]; exact h2.neg.exp

lemma disc_pos (t : ℝ≥0) (w : S.Ω) : 0 < S.disc γ t w := Real.exp_pos _

lemma disc_le_one (hγ : ∀ y, 0 ≤ γ y) (t : ℝ≥0) (w : S.Ω) : S.disc γ t w ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (integral_nonneg fun _ ↦ hγ _))

/-- The set of pairs `(w, t)` with `t < τ(w)`. -/
def alive (O : Set (Eu d)) : Set (S.Ω × ℝ≥0) := {y | (y.2 : ℝ≥0∞) < S.exit O y.1}

lemma measurableSet_alive (hO : IsOpen O) : MeasurableSet (S.alive O) :=
  measurable_swap (measurableSet_lt_exitTime hO S.continuous_path S.measurable_X)

lemma measurableSet_alive_section (hO : IsOpen O) (w : S.Ω) :
    MeasurableSet {t : ℝ≥0 | (t : ℝ≥0∞) < S.exit O w} :=
  measurable_prodMk_left (S.measurableSet_alive hO)

/-- Tonelli's theorem for costs up to the exit time. -/
lemma locc_eq_prod (hO : IsOpen O) (hγ : Measurable γ) {r : Eu d → ℝ≥0∞} (hr : Measurable r) :
    S.locc O γ r = ∫⁻ y, (S.alive O).indicator
      (fun y ↦ ENNReal.ofReal (S.disc γ y.2 y.1) * r (S.X y.2 y.1)) y ∂(S.P.prod dt) := by
  have hm : Measurable ((S.alive O).indicator
      fun y ↦ ENNReal.ofReal (S.disc γ y.2 y.1) * r (S.X y.2 y.1)) :=
    (((S.measurable_disc hγ).comp measurable_swap).ennreal_ofReal.mul
      (hr.comp (S.measurable_uncurry.comp measurable_swap))).indicator (S.measurableSet_alive hO)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  rw [← lintegral_indicator (S.measurableSet_alive_section hO w)]
  rfl

section occ

variable (hO : IsOpen O) (hγ : Measurable γ) (hγ0 : ∀ y, 0 ≤ γ y)
  (hτ : ∫⁻ w, S.exit O w ∂S.P < ⊤) {r : Eu d → ℝ} (hr : IsBdd r)

include hO hγ hγ0 hτ hr

lemma integrable_occ : Integrable ((S.alive O).indicator
    fun y ↦ S.disc γ y.2 y.1 * r (S.X y.2 y.1)) (S.P.prod dt) := by
  obtain ⟨hrm, B, hB⟩ := hr
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hm : Measurable ((S.alive O).indicator fun y ↦ S.disc γ y.2 y.1 * r (S.X y.2 y.1)) :=
    (((S.measurable_disc hγ).comp measurable_swap).mul
      (hrm.comp (S.measurable_uncurry.comp measurable_swap))).indicator (S.measurableSet_alive hO)
  have hbound : Integrable ((S.alive O).indicator fun _ ↦ B) (S.P.prod dt) := by
    refine (integrable_indicator_iff (S.measurableSet_alive hO)).2 (integrableOn_const ?_)
    rw [Measure.prod_apply (S.measurableSet_alive hO)]
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) hτ)
    exact lintegral_congr fun w ↦ dt_lt (S.exit O w)
  refine hbound.mono' hm.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ S.alive O
  · rw [indicator_of_mem hy, indicator_of_mem hy, norm_mul, Real.norm_of_nonneg (S.disc_pos _ _).le]
    exact (mul_le_mul (S.disc_le_one hγ0 _ _) (hB _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul B)
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, norm_zero]

lemma occ_eq_prod : S.occ O γ r = ∫ y, (S.alive O).indicator
    (fun y ↦ S.disc γ y.2 y.1 * r (S.X y.2 y.1)) y ∂(S.P.prod dt) := by
  rw [integral_prod _ (S.integrable_occ hO hγ hγ0 hτ hr)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only
  rw [← integral_indicator (S.measurableSet_alive_section hO w)]
  rfl

/-- The two definitions of expected running costs agree. -/
lemma locc_eq_occ (hr0 : ∀ y, 0 ≤ r y) :
    S.locc O γ (fun y ↦ ENNReal.ofReal (r y)) = ENNReal.ofReal (S.occ O γ r) := by
  rw [S.occ_eq_prod hO hγ hγ0 hτ hr, ofReal_integral_eq_lintegral_ofReal
    (S.integrable_occ hO hγ hγ0 hτ hr) (.of_forall fun y ↦ indicator_nonneg
      (fun y _ ↦ mul_nonneg (S.disc_pos _ _).le (hr0 _)) y),
    S.locc_eq_prod hO hγ hr.1.ennreal_ofReal]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S.alive O
  · rw [indicator_of_mem hy, indicator_of_mem hy, ENNReal.ofReal_mul (S.disc_pos _ _).le]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]

end occ

/-- Monotone convergence for costs up to the exit time. -/
lemma locc_iSup (hO : IsOpen O) (hγ : Measurable γ) {r : ℕ → Eu d → ℝ≥0∞}
    (hr : ∀ n, Measurable (r n)) (hmono : Monotone r) :
    S.locc O γ (fun y ↦ ⨆ n, r n y) = ⨆ n, S.locc O γ (r n) := by
  simp only [S.locc_eq_prod hO hγ (hr _), S.locc_eq_prod hO hγ (Measurable.iSup hr)]
  rw [← lintegral_iSup]
  · refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ S.alive O
    · simp only [indicator_of_mem hy, ENNReal.mul_iSup]
    · simp only [indicator_of_notMem hy, iSup_const]
  · exact fun n ↦ (((S.measurable_disc hγ).comp measurable_swap).ennreal_ofReal.mul
      ((hr n).comp (S.measurable_uncurry.comp measurable_swap))).indicator (S.measurableSet_alive hO)
  · intro m n hmn y
    refine indicator_le_indicator ?_
    exact mul_le_mul_right (hmono hmn _) _

end WeakSolution

/-! ### The control problem -/

namespace ControlProblem

variable {A : Type*} [MeasurableSpace A] (D : ControlProblem d d' A)

section policy

variable (κ : Kernel (Eu d) A) [IsMarkovKernel κ]

/-- The restriction of a policy to the domain `O`. -/
def onO : Kernel D.O A := κ.comap Subtype.val measurable_subtypeVal

instance : IsMarkovKernel (D.onO κ) := by unfold onO; infer_instance

/-- `x ↦ ∫ b(x, a) κ(da | x)` -/
def bκ (x : Eu d) : Eu d := ∫ a, D.b (x, a) ∂κ x

/-- `x ↦ ∫ c(x, a) κ(da | x)` -/
def cκ (x : Eu d) : ℝ := ∫ a, D.c (x, a) ∂κ x

/-- `x ↦ ∫ f(x, a) κ(da | x)` -/
def fκ (x : Eu d) : ℝ := ∫ a, D.f (x, a) ∂κ x

/-- The state processes `X^{x,κ}`: weak solutions of (13). -/
abbrev State (x : Eu d) := WeakSolution D.σ (D.bκ κ) x

variable {κ} {x : Eu d}

/-- The value function `v^κ_τ(x)`, equation (14): the expectation of
`∫₀^{τ_O} Γ_t (∫ f(X_t, a) κ(da | X_t) + τ KL(κ | μ)(X_t)) dt + Γ_{τ_O} g(X_{τ_O})`, with values in
`(-∞, ∞]`. The entropy term is separated, as it is the only one which can be infinite. -/
def cost (S : D.State κ x) (τ : ℝ) : EReal :=
  ((S.occ D.O (D.cκ κ) (D.fκ κ) + S.term (D.cκ κ) D.g : ℝ) : EReal)
    + ((ENNReal.ofReal τ * S.locc D.O (D.cκ κ) fun y ↦ klDiv (κ y) D.μ : ℝ≥0∞) : EReal)

end policy

/-- **The theorems on stochastic differential equations** used in the paper, for the control problem
`D`. For each policy `κ` and `x ∈ O`:

* there is a weak solution (Stroock–Varadhan, Theorem 7.2.1);
* the exit time from `O` has finite expectation (Krylov, *Controlled diffusion processes*,
  Section 2.2, Theorem 4);
* Itô's formula holds for `u ∈ W^{2,p}(O)`, integrated up to the exit time (Krylov, Section 2.10,
  Theorem 1): if `½ tr(σσᵀ D²u) + b^κ·Du - c^κ u = ψ` almost everywhere in `O` with `ψ` bounded and
  Borel, then `𝔼 Γ_τ u(X_τ) = u(x) + 𝔼 ∫₀^τ Γ_t ψ(X_t) dt`.
-/
structure ItoKrylov : Prop where
  exists_weak : ∀ (κ : Kernel (Eu d) A) [IsMarkovKernel κ], ∀ x ∈ D.O, Nonempty (D.State κ x)
  exit_lt : ∀ (κ : Kernel (Eu d) A) [IsMarkovKernel κ], ∀ x ∈ D.O, ∀ S : D.State κ x,
    ∫⁻ w, S.exit D.O w ∂S.P < ⊤
  ito : ∀ (κ : Kernel (Eu d) A) [IsMarkovKernel κ], ∀ x ∈ D.O, ∀ (S : D.State κ x) (u : Jet D.O)
    (D2 : D.O → Matrix (Fin d) (Fin d) ℝ), IsW2p D.p u D2 → ∀ ψ : Eu d → ℝ, IsBdd ψ →
    (∀ᵐ y : D.O ∂leb D.O, halfTr D.σ y (D2 y) + ⟪D.bκ κ y, u.2 (incl D.O y)⟫
      - D.cκ κ y * u.1 (incl D.O y) = ψ y) →
    S.term (D.cκ κ) u = u.ext x + S.occ D.O (D.cκ κ) ψ

variable {D} {κ : Kernel (Eu d) A} [IsMarkovKernel κ] {x : Eu d} (hE : EllipticTheory D.O D.σ D.p)
  (hK : D.ItoKrylov) (hx : x ∈ D.O) (S : D.State κ x)

lemma measurable_cκ : Measurable (D.cκ κ) :=
  (D.measurable_c.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

omit [IsMarkovKernel κ] in
lemma cκ_nonneg (y : Eu d) : 0 ≤ D.cκ κ y := integral_nonneg fun _ ↦ D.nonneg_c _

lemma isBdd_fκ : IsBdd (D.fκ κ) := IsBdd.integral_kernel ⟨D.measurable_f, D.bounded_f⟩ κ

lemma ext_apply (u : Jet D.O) (x : D.O) : u.ext x = u.1 (incl D.O x) :=
  dite_eq_left (subset_closure x.2)

/-- A bounded function on `ℝᵈ`, restricted to `O`. -/
def resO (D : ControlProblem d d' A) {r : Eu d → ℝ} (hr : IsBdd r) : Bb D.O :=
  .mk (fun x ↦ r x) (hr.comp measurable_subtypeVal)

include hK hx in
/-- Two functions in `C¹(Ō)` which agree on `∂O` have the same expected terminal cost. -/
lemma term_congr {u u' : Jet D.O}
    (h : ∀ y : closure D.O, (y : Eu d) ∈ frontier D.O → u.1 y = u'.1 y) :
    S.term (D.cκ κ) u = S.term (D.cκ κ) u' := by
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ w ∂S.P, S.exit D.O w ≠ ⊤ := by
    have hm : Measurable (S.exit D.O) := by
      have h2 : ∀ w, S.exit D.O w = dt {t : ℝ≥0 | (t : ℝ≥0∞) < S.exit D.O w} := fun w ↦
        (dt_lt _).symm
      rw [funext h2]
      exact measurable_measure_prodMk_left (S.measurableSet_alive D.isOpen_O)
    exact (ae_lt_top hm (hK.exit_lt κ x hx S).ne).mono fun w hw ↦ hw.ne
  filter_upwards [h1, S.init] with w hw h0
  have hf : S.X (S.exit D.O w).toNNReal w ∈ frontier D.O :=
    mem_frontier_exit D.isOpen_O (S.continuous_path w) (by rw [h0]; exact hx) hw
  have hc := frontier_subset_closure hf
  have h3 : u.ext (S.X (S.exit D.O w).toNNReal w) = u'.ext (S.X (S.exit D.O w).toNNReal w) := by
    rw [Jet.ext, Jet.ext, dite_eq_left hc, dite_eq_left hc]
    exact h ⟨_, hc⟩ hf
  simp only [h3]

include hK in
/-- The solution operator is the expected discounted running cost:
`(G κ r)(x) = 𝔼 ∫₀^τ Γ_t r(X_t) dt`. -/
theorem E_eq_occ {r : Eu d → ℝ} (hr : IsBdd r) :
    (model hE).E (D.onO κ) (D.resO hr) ⟨x, hx⟩ = S.occ D.O (D.cκ κ) r := by
  set u := (model hE).G (D.onO κ) (Bb.toLp D.p (leb D.O) (D.resO hr))
  obtain ⟨⟨D2, hD2, hae⟩, h0⟩ := (D.mem_dom_iff (D.onO κ) _ u).1 ((model hE).G_spec (D.onO κ) _)
  have h1 := hK.ito κ x hx S u D2 hD2 (fun y ↦ -1 * r y) (hr.const_mul (-1)) (by
    filter_upwards [hae, Bb.coeFn_toLp D.p (leb D.O) (D.resO hr)] with y h1 h2
    have h3 : (Bb.toLp D.p (leb D.O) (D.resO hr) : Lp ℝ D.p (leb D.O)) y = r y := h2
    change halfTr D.σ y (D2 y) + ⟪D.bκ κ y, u.2 (incl D.O y)⟫ - D.cκ κ y * u.1 (incl D.O y)
      + (Bb.toLp D.p (leb D.O) (D.resO hr) : Lp ℝ D.p (leb D.O)) y = 0 at h1
    rw [h3] at h1
    linarith)
  have h2 : S.term (D.cκ κ) u = 0 := by
    rw [term_congr hK hx S (u' := 0) fun y hy ↦ h0 y hy]
    have : ∀ y, (0 : Jet D.O).ext y = 0 := fun y ↦ by
      rw [Jet.ext]; split_ifs <;> rfl
    simp [WeakSolution.term, this]
  have h3 : S.occ D.O (D.cκ κ) (fun y ↦ -1 * r y) = -S.occ D.O (D.cκ κ) r := by
    simp only [WeakSolution.occ, neg_one_mul, mul_neg, integral_neg]
  rw [h2, h3, ext_apply u ⟨x, hx⟩] at h1
  change u.1 (incl D.O ⟨x, hx⟩) = _
  linarith

include hK in
/-- The unregularised cost of a policy is the solution of the on-policy Bellman equation. -/
theorem ev_V_eq_cost : (model hE).ev ((model hE).V (D.onO κ) 0) ⟨x, hx⟩
    = S.occ D.O (D.cκ κ) (D.fκ κ) + S.term (D.cκ κ) D.g := by
  set M := model hE
  set u := M.V (D.onO κ) 0
  have hu := M.solves_V (D.onO κ) 0
  rw [add_zero] at hu
  obtain ⟨⟨D2, hD2, hae⟩, hg⟩ := (solves_iff hE _ u).1 hu
  have h1 := hK.ito κ x hx S u D2 hD2 (fun y ↦ -1 * D.fκ κ y) (isBdd_fκ.const_mul (-1)) (by
    filter_upwards [hae] with y h1
    have h2 : avg (D.onO κ) (M.q u) y
        = ⟪D.bκ κ y, u.2 (incl D.O y)⟫ - D.cκ κ y * u.1 (incl D.O y) + D.fκ κ y := by
      rw [ExitModel.q, map_add, Bb.add_apply]
      exact congrArg₂ _ (D.avg_ℓB (D.onO κ) u y) rfl
    rw [h2] at h1
    linarith)
  have h3 : S.occ D.O (D.cκ κ) (fun y ↦ -1 * D.fκ κ y) = -S.occ D.O (D.cκ κ) (D.fκ κ) := by
    simp only [WeakSolution.occ, neg_one_mul, mul_neg, integral_neg]
  rw [term_congr hK hx S hg, h3, ext_apply u ⟨x, hx⟩] at h1
  change u.1 (incl D.O ⟨x, hx⟩) = _
  linarith

variable [MeasurableSpace.CountablyGenerated A]

include hK in
/-- The entropy cost, by monotone convergence. -/
theorem Ekl_eq_locc : (model hE).Ekl (D.onO κ) ⟨x, hx⟩
    = S.locc D.O (D.cκ κ) fun y ↦ klDiv (κ y) D.μ := by
  have hm : ∀ n : ℕ, Measurable fun y ↦ min (klDiv (κ y) D.μ) (n : ℝ≥0∞) := fun n ↦
    (measurable_klDiv_kernel κ (Kernel.const _ D.μ)).min measurable_const
  have hb : ∀ n : ℕ, IsBdd fun y ↦ (min (klDiv (κ y) D.μ) (n : ℝ≥0∞)).toReal := fun n ↦
    ⟨(hm n).ennreal_toReal, n, fun y ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal n.cast_nonneg (by simp)⟩
  have h1 : (fun y ↦ klDiv (κ y) D.μ) = fun y ↦ ⨆ n : ℕ, min (klDiv (κ y) D.μ) (n : ℝ≥0∞) := by
    ext y
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [h1, S.locc_iSup D.isOpen_O measurable_cκ hm fun m n hmn y ↦
    min_le_min_left _ (by exact_mod_cast hmn)]
  refine iSup_congr fun n ↦ ?_
  have h2 : (fun y ↦ min (klDiv (κ y) D.μ) (n : ℝ≥0∞))
      = fun y ↦ ENNReal.ofReal (min (klDiv (κ y) D.μ) (n : ℝ≥0∞)).toReal := by
    ext y
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))]
  rw [h2, S.locc_eq_occ D.isOpen_O measurable_cκ cκ_nonneg (hK.exit_lt κ x hx S) (hb n)
    fun y ↦ ENNReal.toReal_nonneg, ← E_eq_occ hE hK hx S (hb n)]
  rfl

include hK in
/-- **The value function is the solution of the Bellman equation** (Proposition 2.2), for all
policies and all weak solutions. -/
theorem cost_eq (τ : ℝ) : D.cost S τ = (model hE).value (D.onO κ) τ ⟨x, hx⟩ := by
  rw [cost, ExitModel.value, ev_V_eq_cost hE hK hx S, Ekl_eq_locc hE hK hx S]

end ControlProblem

end EntropyAnnealing
