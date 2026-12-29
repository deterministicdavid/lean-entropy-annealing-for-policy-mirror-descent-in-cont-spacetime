module

public import EntropyAnnealing.Diffusion

/-!
# The results of the paper

The theorems of Section 2 for the control problem `D`, stated with the expected cost
`ControlProblem.cost S τ` of weak solutions `S` of the state equation. There are two hypotheses, which
are theorems in the literature and which are not proved here:

* `hE : EllipticTheory D.O D.σ D.p` (linear Dirichlet problems in `W^{2,p}(O)`, Lemma A.1);
* `hK : D.ItoKrylov` (existence of weak solutions, integrability of the exit time, and Itô's formula
  for `W^{2,p}` functions).

All points `x` are in the open set `O`; on `∂O` all value functions are equal to `g`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter TopologicalSpace Module
open Real (exp log)
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace

noncomputable section

namespace EntropyAnnealing

namespace ControlProblem

variable {d d' : ℕ} {A : Type*} [MeasurableSpace A] (D : ControlProblem d d' A)

/-! ### Policies on the whole space -/

/-- Extension of a function on `O × A` by `0`. -/
def extZ (Z : Bb (D.O × A)) : Bb (Eu d × A) :=
  .mk (Function.extend (fun y : D.O × A ↦ ((y.1 : Eu d), y.2)) Z 0) <| by
    have he : MeasurableEmbedding fun y : D.O × A ↦ ((y.1 : Eu d), y.2) :=
      (MeasurableEmbedding.subtypeVal D.isOpen_O.measurableSet).prodMap .id
    refine ⟨he.measurable_extend Z.measurable measurable_const, ‖Z‖, fun y ↦ ?_⟩
    by_cases hy : ∃ z : D.O × A, ((z.1 : Eu d), z.2) = y
    · obtain ⟨z, rfl⟩ := hy
      rw [he.injective.extend_apply Z 0 z]; exact Z.abs_apply_le z
    · rw [Function.extend_apply' _ _ _ hy]; simp

lemma extZ_mem (Z : Bb (D.O × A)) (x : D.O) (a : A) : D.extZ Z ((x : Eu d), a) = Z (x, a) := by
  have he : Function.Injective fun y : D.O × A ↦ ((y.1 : Eu d), y.2) := fun y z h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  exact he.extend_apply Z 0 (x, a)

lemma extZ_notMem (Z : Bb (D.O × A)) {x : Eu d} (hx : x ∉ D.O) (a : A) : D.extZ Z (x, a) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hx (by
    simp only [Prod.mk.injEq] at hz
    exact hz.1 ▸ z.1.2)

/-- The policy `𝛑(Z)`, equation (17): `𝛑(Z)(da | x) ∝ exp (Z(x, a)) μ(da)` for `x ∈ O`, and
`𝛑(Z)(da | x) = μ(da)` for `x ∉ O`. -/
def policy (Z : Bb (D.O × A)) : Kernel (Eu d) A := gibbs D.μ (D.extZ Z)

instance (Z : Bb (D.O × A)) : IsMarkovKernel (D.policy Z) := by unfold policy; infer_instance

lemma policy_mem (Z : Bb (D.O × A)) (x : D.O) :
    D.policy Z x = D.μ.tilted fun a ↦ Z (x, a) := by
  rw [policy, gibbs_apply]; simp only [extZ_mem]

lemma policy_notMem (Z : Bb (D.O × A)) {x : Eu d} (hx : x ∉ D.O) : D.policy Z x = D.μ := by
  rw [policy, gibbs_apply]; simp only [D.extZ_notMem Z hx]; exact tilted_zero D.μ

lemma onO_policy (Z : Bb (D.O × A)) : D.onO (D.policy Z) = gibbs D.μ Z :=
  Kernel.ext fun x ↦ by rw [onO, Kernel.comap_apply, policy_mem, gibbs_apply]

/-- Each policy on `O` is the restriction of a policy on `ℝᵈ`. -/
lemma exists_onO_eq (κ : Kernel D.O A) [IsMarkovKernel κ] :
    ∃ (η : Kernel (Eu d) A) (_ : IsMarkovKernel η), D.onO η = κ := by
  classical
  obtain ⟨x₀, hx₀⟩ := D.isConnected_O.nonempty
  let ρ : Eu d → D.O := fun x ↦ if h : x ∈ D.O then ⟨x, h⟩ else ⟨x₀, hx₀⟩
  have hρ : Measurable ρ :=
    Measurable.dite (f := fun x : D.O ↦ x) (g := fun _ ↦ ⟨x₀, hx₀⟩) measurable_id
      measurable_const D.isOpen_O.measurableSet
  refine ⟨κ.comap ρ hρ, inferInstance, Kernel.ext fun x ↦ ?_⟩
  rw [onO, Kernel.comap_apply, Kernel.comap_apply]
  exact congrArg κ (dite_eq_left x.2)

/-- The optimal value function `v*_τ(x)`: the infimum of the cost over all policies and all weak
solutions of the state equation, equation (15). -/
def optCost (τ : ℝ) (x : Eu d) : EReal :=
  ⨅ (κ : Kernel (Eu d) A) (_ : IsMarkovKernel κ) (S : D.State κ x), D.cost S τ

variable {D} [MeasurableSpace.CountablyGenerated A] (hE : EllipticTheory D.O D.σ D.p)
  (hK : D.ItoKrylov) {x : Eu d} {Z₀ : Bb (D.O × A)}

/-! ### The equations -/

/-- `v^{𝛑(Z)}_τ` as an element of `W^{2,p}(O)`, that is, the pair `(v, Dv)`. -/
abbrev v (τ : ℝ) (Z : Bb (D.O × A)) : Jet D.O := (model hE).Vπ τ Z

omit [MeasurableSpace.CountablyGenerated A] in
/-- `v^{𝛑(Z)}_τ` is the unique solution in `W^{2,p}(O)` of the on-policy Bellman equation (18)
(Proposition 2.2). -/
theorem v_iff (τ : ℝ) (Z : Bb (D.O × A)) (u : Jet D.O) :
    u = v hE τ Z ↔
      (∃ D2, IsW2p D.p u D2 ∧ ∀ᵐ x : D.O ∂leb D.O, halfTr D.σ x (D2 x)
        + (∫ a, (⟪D.b (x, a), u.2 (incl D.O x)⟫ - D.c (x, a) * u.1 (incl D.O x) + D.f (x, a))
            ∂D.policy Z x + τ * (klDiv (D.policy Z x) D.μ).toReal) = 0) ∧
        ∀ x : closure D.O, (x : Eu d) ∈ frontier D.O → u.1 x = D.g.1 x := by
  have h : (model hE).Solves (Bb.toLp D.p (leb D.O) (avg (gibbs D.μ Z) ((model hE).q u)
      + τ • kl D.μ Z)) u ↔ _ := solves_iff hE _ u
  have h' : u = v hE τ Z ↔ (model hE).Solves (Bb.toLp D.p (leb D.O)
      (avg (gibbs D.μ Z) ((model hE).q u) + τ • kl D.μ Z)) u :=
    ⟨fun hu ↦ by rw [hu]; exact (model hE).solves_V _ _, fun hu ↦ (model hE).eq_V hu⟩
  rw [h', h]
  refine and_congr_left' (exists_congr fun D2 ↦ and_congr_right' ?_)
  refine eventually_congr (.of_forall fun y ↦ ?_)
  rw [Bb.add_apply, Bb.smul_apply, kl_apply, D.policy_mem, ← gibbs_apply]
  rfl

omit [MeasurableSpace.CountablyGenerated A] in
/-- **Proposition 2.2**, last claim: `tr(σσᵀ D²v) ∈ L^∞(O)` for `v = v^{𝛑(Z)}_τ`. -/
theorem trace_bounded (τ : ℝ) (Z : Bb (D.O × A)) : ∃ D2, IsW2p D.p (v hE τ Z) D2 ∧
    ∃ B : ℝ, ∀ᵐ x : D.O ∂leb D.O, |(D.σ x * (D.σ x)ᵀ * D2 x).trace| ≤ B := by
  obtain ⟨⟨D2, hD2, hae⟩, -⟩ := (solves_iff hE _ _).1
    ((model hE).solves_V (gibbs D.μ Z) (τ • kl D.μ Z))
  refine ⟨D2, hD2, 2 * ‖avg (gibbs D.μ Z) ((model hE).q (v hE τ Z)) + τ • kl D.μ Z‖, ?_⟩
  filter_upwards [hae] with x hx
  have h1 := Bb.abs_apply_le (avg (gibbs D.μ Z) ((model hE).q (v hE τ Z)) + τ • kl D.μ Z) x
  have h2 : (D.σ x * (D.σ x)ᵀ * D2 x).trace
      = -2 * (avg (gibbs D.μ Z) ((model hE).q (v hE τ Z)) + τ • kl D.μ Z) x := by
    have : 1 / 2 * (D.σ x * (D.σ x)ᵀ * D2 x).trace
      + (avg (gibbs D.μ Z) ((model hE).q (v hE τ Z)) + τ • kl D.μ Z) x = 0 := hx
    linarith
  rw [h2, abs_mul, abs_neg, abs_two]
  linarith

/-- The mirror descent flow (6): `∂_s Z_s = -(b·Dv - c v + f + τ_s Z_s)` with
`v = v^{𝛑(Z_s)}_{τ_s}`, for `s ≥ 0`. The derivative is taken in `B_b(O × A)`. -/
def IsFlow (τ : ℝ → ℝ) (Z : ℝ → Bb (D.O × A)) : Prop := (model hE).IsFlow τ Z

omit [MeasurableSpace.CountablyGenerated A] in
theorem isFlow_iff (τ : ℝ → ℝ) (Z : ℝ → Bb (D.O × A)) : IsFlow hE τ Z ↔
    ∀ s ∈ Ici (0 : ℝ), ∃ Z' : Bb (D.O × A), HasDerivWithinAt Z Z' (Ici 0) s ∧ ∀ (x : D.O) (a : A),
      Z' (x, a) = -(⟪D.b (x, a), (v hE (τ s) (Z s)).2 (incl D.O x)⟫
        - D.c (x, a) * (v hE (τ s) (Z s)).1 (incl D.O x) + D.f (x, a) + τ s * Z s (x, a)) := by
  refine forall₂_congr fun s _ ↦ ⟨fun h ↦ ⟨_, h, fun x a ↦ rfl⟩, ?_⟩
  rintro ⟨Z', h, h'⟩
  exact h.congr_deriv (Bb.ext fun y ↦ h' y.1 y.2)

omit [MeasurableSpace.CountablyGenerated A] in
/-- The HJB equation (22) of the regularised problem. -/
theorem isHJB_iff (τ : ℝ) (u : Jet D.O) : (model hE).IsHJB τ u ↔
    (∃ D2, IsW2p D.p u D2 ∧ ∀ᵐ x : D.O ∂leb D.O, halfTr D.σ x (D2 x) + -τ * log (∫ a, exp (-τ⁻¹ *
      (⟪D.b (x, a), u.2 (incl D.O x)⟫ - D.c (x, a) * u.1 (incl D.O x) + D.f (x, a))) ∂D.μ) = 0) ∧
      ∀ x : closure D.O, (x : Eu d) ∈ frontier D.O → u.1 x = D.g.1 x := solves_iff hE _ u

/-! ### Costs of weak solutions -/

section cost

variable {hE}

include hK

lemma cost_policy (hx : x ∈ D.O) {τ : ℝ} (hτ : 0 ≤ τ) {Z : Bb (D.O × A)}
    (S : D.State (D.policy Z) x) :
    D.cost S τ = ((v hE τ Z).1 (incl D.O ⟨x, hx⟩) : EReal) := by
  rw [cost_eq hE hK hx S τ]
  simp only [D.onO_policy Z]
  exact (model hE).value_gibbs hτ Z ⟨x, hx⟩

lemma cost_policy_zero (hx : x ∈ D.O) {Z : Bb (D.O × A)} (S : D.State (D.policy Z) x) :
    D.cost S 0 = ((model hE).ev ((model hE).V (gibbs D.μ Z) 0) ⟨x, hx⟩ : EReal) := by
  rw [cost_eq hE hK hx S 0]
  simp only [D.onO_policy Z]
  exact (model hE).value_zero (gibbs D.μ Z) ⟨x, hx⟩

lemma optCost_eq (hx : x ∈ D.O) {τ : ℝ} (hτ : 0 < τ) :
    D.optCost τ x = ((model hE).ev ((model hE).Vopt τ) ⟨x, hx⟩ : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun κ hκ ↦ le_iInf fun S ↦ ?_)
  · obtain ⟨S⟩ := hK.exists_weak (D.policy ((model hE).Zopt τ)) x hx
    refine iInf₂_le_of_le (D.policy ((model hE).Zopt τ)) inferInstance (iInf_le_of_le S ?_)
    rw [cost_policy (hE := hE) hK hx hτ.le S, v, (model hE).Vπ_Zopt hτ]
    rfl
  · rw [cost_eq hE hK hx S τ]
    exact (model hE).Vopt_le_value _ hτ _

lemma optCost_zero_eq [TopologicalSpace A] [SeparableSpace A] [Nonempty A]
    (hc : (model hE).IsCont) (hx : x ∈ D.O) :
    D.optCost 0 x = ((model hE).ev (model hE).Vopt₀ ⟨x, hx⟩ : EReal) := by
  rw [← ExitModel.optValue_zero hc]
  refine le_antisymm (le_iInf fun κ ↦ ?_) (le_iInf₂ fun κ hκ ↦ le_iInf fun S ↦ ?_)
  · obtain ⟨κ, hκ⟩ := κ
    obtain ⟨η, hη, hηκ⟩ := D.exists_onO_eq κ
    obtain ⟨S⟩ := hK.exists_weak η x hx
    refine iInf₂_le_of_le η hη (iInf_le_of_le S (le_of_eq ?_))
    rw [cost_eq hE hK hx S 0]
    simp only [hηκ]
  · rw [cost_eq hE hK hx S 0]
    exact iInf_le (fun κ : {κ : Kernel D.O A // IsMarkovKernel κ} ↦
      have := κ.2; (model hE).value κ.1 0 ⟨x, hx⟩) ⟨D.onO κ, inferInstance⟩

end cost

/-! ### Well-posedness and the regularised problem -/

include hK in
/-- **Proposition 2.2.** The value function of a Gibbs policy is finite and equal to the solution
of the on-policy Bellman equation, see `v_iff`. -/
theorem value_eq (hx : x ∈ D.O) {τ : ℝ} (hτ : 0 ≤ τ) {Z : Bb (D.O × A)}
    (S : D.State (D.policy Z) x) : D.cost S τ = ((v hE τ Z).1 (incl D.O ⟨x, hx⟩) : EReal) :=
  cost_policy hK hx hτ S

omit [MeasurableSpace.CountablyGenerated A] in
/-- **Theorem 2.3.** For each continuous scheduler the mirror descent flow has exactly one solution
with a given initial value, and this solution is of class `C¹`. -/
theorem wellPosedness {τ : ℝ → ℝ} (hτ : ContinuousOn τ (Ici 0)) (Z₀ : Bb (D.O × A)) :
    (∃ Z : ℝ → Bb (D.O × A), Z 0 = Z₀ ∧ IsFlow hE τ Z ∧
      ContinuousOn (fun s ↦ derivWithin Z (Ici 0) s) (Ici 0)) ∧
      ∀ Z Z' : ℝ → Bb (D.O × A), Z 0 = Z' 0 → IsFlow hE τ Z → IsFlow hE τ Z' →
        EqOn Z Z' (Ici 0) := by
  obtain ⟨⟨Z, h0, hZ⟩, huniq⟩ := (model hE).existsUnique_flow hτ Z₀
  refine ⟨⟨Z, h0, hZ, (hZ.continuousOn_deriv hτ).congr fun s hs ↦ ?_⟩, huniq⟩
  exact (hZ s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)

section regularised

variable {τ τ' : ℝ → ℝ} {Z : ℝ → Bb (D.O × A)} {s : ℝ}

/-- `∫ (L^a v + f + τ ln (d𝛑(Z)/dμ))² 𝛑(Z)(da | x)` with `v = v^{𝛑(Z)}_τ`, extended by `0`. The term
`½ tr(σσᵀ D²v)` in `L^a v` is replaced by its bounded version given by the Bellman equation, see
`adv_ae`. -/
def sqAdv (τ : ℝ) (Z : Bb (D.O × A)) : Eu d → ℝ := Function.extend Subtype.val
  (avg (gibbs D.μ Z) ((model hE).adv τ Z * (model hE).adv τ Z)) 0

/-- `KL(𝛑(Z) | μ)`, a bounded function. -/
def klPolicy (D : ControlProblem d d' A) (Z : Bb (D.O × A)) (y : Eu d) : ℝ :=
  (klDiv (D.policy Z y) D.μ).toReal

omit [MeasurableSpace.CountablyGenerated A] in
/-- The meaning of `ExitModel.adv`: for almost every `x ∈ O` and `μ`-almost every `a` it is
`L^a v(x) + f(x, a) + τ ln (d𝛑(Z)/dμ)(a | x)`. -/
theorem adv_ae (τ : ℝ) (Z : Bb (D.O × A)) : ∃ D2, IsW2p D.p (v hE τ Z) D2 ∧
    ∀ᵐ x : D.O ∂leb D.O, ∀ᵐ a ∂D.μ, (model hE).adv τ Z (x, a) = halfTr D.σ x (D2 x)
      + ⟪D.b (x, a), (v hE τ Z).2 (incl D.O x)⟫ - D.c (x, a) * (v hE τ Z).1 (incl D.O x)
      + D.f (x, a) + τ * log ((D.policy Z x).rnDeriv D.μ a).toReal := by
  obtain ⟨⟨D2, hD2, hae⟩, -⟩ := (solves_iff hE _ _).1
    ((model hE).solves_V (gibbs D.μ Z) (τ • kl D.μ Z))
  refine ⟨D2, hD2, ?_⟩
  filter_upwards [hae] with x hx
  filter_upwards [log_rnDeriv_tilted_left_self (integrable_exp_section Z x D.μ)] with a ha
  rw [policy_mem, ha]
  change (((model hE).q (v hE τ Z)) (x, a) + τ * (Z (x, a) - lme D.μ Z x))
    - (avg (gibbs D.μ Z) ((model hE).q (v hE τ Z)) + τ • kl D.μ Z) x = _
  have h1 : (avg (gibbs D.μ Z) ((model hE).q (v hE τ Z)) + τ • kl D.μ Z) x
      = -halfTr D.σ x (D2 x) := by
    have : halfTr D.σ x (D2 x)
      + (avg (gibbs D.μ Z) ((model hE).q (v hE τ Z)) + τ • kl D.μ Z) x = 0 := hx
    linarith
  rw [h1]
  change (⟪D.b (x, a), (v hE τ Z).2 (incl D.O x)⟫ - D.c (x, a) * (v hE τ Z).1 (incl D.O x)
    + D.f (x, a) + _) - _ = _
  rw [lme_apply]; ring

include hK in
omit [MeasurableSpace.CountablyGenerated A] in
/-- Expected running costs under a policy, for functions which are given on `O`. -/
lemma occ_eq (hx : x ∈ D.O) {Z : Bb (D.O × A)} (S : D.State (D.policy Z) x) {r : Eu d → ℝ}
    (hr : IsBdd r) {r' : Bb D.O} (h : ∀ y : D.O, r y = r' y) :
    S.occ D.O (D.cκ (D.policy Z)) r = (model hE).E (gibbs D.μ Z) r' ⟨x, hx⟩ := by
  have h1 : D.resO hr = r' := Bb.ext fun y ↦ h y
  rw [← E_eq_occ hE hK hx S hr, h1]
  simp only [D.onO_policy Z]

omit [MeasurableSpace.CountablyGenerated A] in
lemma isBdd_extend (r : Bb D.O) : IsBdd (Function.extend Subtype.val r (0 : Eu d → ℝ)) := by
  have he := MeasurableEmbedding.subtypeVal D.isOpen_O.measurableSet
  refine ⟨he.measurable_extend r.measurable measurable_const, ‖r‖, fun y ↦ ?_⟩
  by_cases hy : ∃ z : D.O, (z : Eu d) = y
  · obtain ⟨z, rfl⟩ := hy
    rw [he.injective.extend_apply r 0 z]; exact r.abs_apply_le z
  · rw [Function.extend_apply' _ _ _ hy]; simp

omit [MeasurableSpace.CountablyGenerated A] in
lemma isBdd_klPolicy (Z : Bb (D.O × A)) : IsBdd (D.klPolicy Z) := by
  have h : D.klPolicy Z = kl D.μ (D.extZ Z) := funext fun y ↦ (kl_apply D.μ _ y).symm
  rw [h]; exact Bb.isBdd _

omit [MeasurableSpace.CountablyGenerated A] in
lemma klPolicy_eq (Z : Bb (D.O × A)) (y : D.O) : D.klPolicy Z y = kl D.μ Z y := by
  rw [klPolicy, policy_mem, kl_apply, gibbs_apply]

include hE hK in
omit [MeasurableSpace.CountablyGenerated A] in
/-- Expected running costs do not change if the cost is modified on a Lebesgue null set. -/
theorem occ_congr_ae (hx : x ∈ D.O) {κ : Kernel (Eu d) A} [IsMarkovKernel κ] (S : D.State κ x)
    {r r' : Eu d → ℝ} (hr : IsBdd r) (hr' : IsBdd r') (h : ∀ᵐ y : D.O ∂leb D.O, r y = r' y) :
    S.occ D.O (D.cκ κ) r = S.occ D.O (D.cκ κ) r' := by
  have h1 : Bb.toLp D.p (leb D.O) (D.resO hr) = Bb.toLp D.p (leb D.O) (D.resO hr') :=
    (Bb.toLp_eq_iff D.p (leb D.O) _ _).2 h
  rw [← E_eq_occ hE hK hx S hr, ← E_eq_occ hE hK hx S hr', ExitModel.E_apply, ExitModel.E_apply]
  exact congrArg (fun h ↦ (model hE).ev ((model hE).G (D.onO κ) h) ⟨x, hx⟩) h1

include hK in
omit [MeasurableSpace.CountablyGenerated A] in
/-- **Theorem 2.4.** The derivative of `s ↦ v^{𝛑(Z_s)}_{τ_s}(x)` along the flow is
`-𝔼 ∫₀^τ Γ_t F(X_t) dt + τ'_s 𝔼 ∫₀^τ Γ_t KL(π | μ)(X_t) dt` with
`F(y) = ∫ (L^a v(y) + f(y, a) + τ_s ln (dπ/dμ)(a | y))² π(da | y)`, where `π = 𝛑(Z_s)` and
`v = v^{𝛑(Z_s)}_{τ_s}`. As `D²v` is defined almost everywhere, `F` is a bounded Borel version of
this function. By `occ_congr_ae` it does not matter which one. -/
theorem cost_derivative (hZ : IsFlow hE τ Z) (hs : 0 ≤ s) {τ's : ℝ}
    (hτ : HasDerivWithinAt τ τ's (Ici 0) s) :
    ∃ D2, IsW2p D.p (v hE (τ s) (Z s)) D2 ∧ ∃ F : Eu d → ℝ, IsBdd F ∧
      (∀ᵐ y : D.O ∂leb D.O, F y = ∫ a, (halfTr D.σ y (D2 y)
        + ⟪D.b (y, a), (v hE (τ s) (Z s)).2 (incl D.O y)⟫
        - D.c (y, a) * (v hE (τ s) (Z s)).1 (incl D.O y) + D.f (y, a)
        + τ s * log ((D.policy (Z s) y).rnDeriv D.μ a).toReal) ^ 2 ∂D.policy (Z s) y) ∧
      ∀ (x) (hx : x ∈ D.O) (S : D.State (D.policy (Z s)) x),
        HasDerivWithinAt (fun r ↦ (v hE (τ r) (Z r)).1 (incl D.O ⟨x, hx⟩))
          (-S.occ D.O (D.cκ (D.policy (Z s))) F
            + τ's * S.occ D.O (D.cκ (D.policy (Z s))) (D.klPolicy (Z s))) (Ici 0) s := by
  obtain ⟨D2, hD2, hae⟩ := adv_ae hE (τ s) (Z s)
  refine ⟨D2, hD2, sqAdv hE (τ s) (Z s), isBdd_extend _, ?_, fun x hx S ↦ ?_⟩
  · filter_upwards [hae] with y hy
    have h1 : sqAdv hE (τ s) (Z s) y = avg (gibbs D.μ (Z s))
        ((model hE).adv (τ s) (Z s) * (model hE).adv (τ s) (Z s)) y :=
      Subtype.val_injective.extend_apply _ _ y
    rw [h1, avg_apply, gibbs_apply, ← D.policy_mem]
    refine integral_congr_ae ?_
    have hac : D.policy (Z s) y ≪ D.μ := by
      rw [D.policy_mem]; exact tilted_absolutelyContinuous D.μ _
    filter_upwards [hac.ae_le hy] with a ha
    rw [Bb.mul_apply, ha, sq]
  · rw [sqAdv, occ_eq hE hK hx S (isBdd_extend _) fun y ↦
        Subtype.val_injective.extend_apply _ _ y,
      occ_eq hE hK hx S (isBdd_klPolicy (Z s)) (klPolicy_eq (Z s))]
    exact ExitModel.IsFlow.hasDerivWithinAt_value hZ hs hτ ⟨x, hx⟩

omit [MeasurableSpace.CountablyGenerated A] in
/-- **Theorem 2.4.** For decreasing schedulers the value function decreases along the flow. -/
theorem cost_antitone (hZ : IsFlow hE τ Z)
    (hτ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) (hτ' : AntitoneOn τ (Ici 0))
    (x : D.O) : AntitoneOn (fun r ↦ (v hE (τ r) (Z r)).1 (incl D.O x)) (Ici 0) :=
  ExitModel.IsFlow.antitoneOn_value hZ hτ hτ' x

include hK in
/-- **Proposition 2.5.** The HJB equation has exactly one solution `u` in `W^{2,p}(O)`, it is
the optimal value function, and the policy `𝛑(Z*)` with `Z* = -(b·Du - c u + f) / τ` is optimal. -/
theorem verification {τ : ℝ} (hτ : 0 < τ) : ∃ u : Jet D.O, (model hE).IsHJB τ u ∧
    (∀ u', (model hE).IsHJB τ u' → u' = u) ∧
    ∃ Z : Bb (D.O × A), (∀ (x : D.O) (a : A), Z (x, a) = -τ⁻¹ * (⟪D.b (x, a), u.2 (incl D.O x)⟫
        - D.c (x, a) * u.1 (incl D.O x) + D.f (x, a))) ∧
      ∀ (x) (hx : x ∈ D.O), D.optCost τ x = (u.1 (incl D.O ⟨x, hx⟩) : EReal) ∧
        ∀ S : D.State (D.policy Z) x, D.cost S τ = D.optCost τ x := by
  refine ⟨(model hE).Vopt τ, (model hE).isHJB_Vopt hτ, fun u' hu' ↦
    ((model hE).existsUnique_isHJB hτ).unique hu' ((model hE).isHJB_Vopt hτ),
    (model hE).Zopt τ, fun x a ↦ rfl, fun x hx ↦ ⟨optCost_eq hK hx hτ, fun S ↦ ?_⟩⟩
  rw [cost_policy (hE := hE) hK hx hτ.le S, optCost_eq (hE := hE) hK hx hτ, v,
    (model hE).Vπ_Zopt hτ]
  rfl

/-- `KL(𝛑(Y) | 𝛑(Z))`, a bounded function. -/
def klPolicies (D : ControlProblem d d' A) (Y Z : Bb (D.O × A)) (y : Eu d) : ℝ :=
  (klDiv (D.policy Y y) (D.policy Z y)).toReal

include hK in
/-- **Proposition 2.6.** The error bound for a decreasing scheduler and the regularised problem
with parameter `θ`. Here `Y` is the log-density of the optimal policy `π*_θ`, `S'` is a weak
solution for `π*_θ`, `weight τ s = ∫₀ˢ exp (∫₀ʳ τ) dr` and
`excess τ θ s = ∫₀ˢ (τ_r - θ)⁺ exp (∫₀ʳ τ) dr`. -/
theorem error_bound (hZ : IsFlow hE τ Z)
    (hτ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) (hτ' : AntitoneOn τ (Ici 0))
    (hτ0 : 0 ≤ τ s) (hs : 0 < s) {θ : ℝ} (hθ : 0 < θ) (hx : x ∈ D.O)
    (S : D.State (D.policy (Z s)) x) (S' : D.State (D.policy ((model hE).Zopt θ)) x) :
    D.cost S (τ s) ≤ D.optCost θ x
      + ((1 / weight τ s * S'.occ D.O (D.cκ (D.policy ((model hE).Zopt θ)))
            (D.klPolicies ((model hE).Zopt θ) (Z 0))
          + excess τ θ s / weight τ s * S'.occ D.O (D.cκ (D.policy ((model hE).Zopt θ)))
            (D.klPolicy ((model hE).Zopt θ)) : ℝ) : EReal) := by
  have h1 : IsBdd (D.klPolicies ((model hE).Zopt θ) (Z 0)) := by
    have : D.klPolicies ((model hE).Zopt θ) (Z 0)
        = klRel D.μ (D.extZ ((model hE).Zopt θ)) (D.extZ (Z 0)) :=
      funext fun y ↦ (klRel_apply D.μ _ _ y).symm
    rw [this]; exact Bb.isBdd _
  have h2 : ∀ y : D.O, D.klPolicies ((model hE).Zopt θ) (Z 0) y
      = klRel D.μ ((model hE).Zopt θ) (Z 0) y := fun y ↦ by
    rw [klPolicies, policy_mem, policy_mem, klRel_apply, gibbs_apply, gibbs_apply]
  rw [cost_policy (hE := hE) hK hx hτ0 S, optCost_eq (hE := hE) hK hx hθ,
    occ_eq hE hK hx S' h1 h2,
    occ_eq hE hK hx S' (isBdd_klPolicy ((model hE).Zopt θ)) (klPolicy_eq ((model hE).Zopt θ))]
  have h3 := ExitModel.IsFlow.value_sub_le (M := model hE) hZ hτ hτ' hs hθ ⟨x, hx⟩
  exact_mod_cast sub_le_iff_le_add'.1 h3

include hK in
/-- **Corollary 2.8.** Exponential convergence for the constant scheduler `θ`. -/
theorem error_bound_const {θ : ℝ} (hθ : 0 < θ) (hZ : IsFlow hE (fun _ ↦ θ) Z) (hs : 0 < s)
    (hx : x ∈ D.O) (S : D.State (D.policy (Z s)) x)
    (S' : D.State (D.policy ((model hE).Zopt θ)) x) :
    D.optCost θ x ≤ D.cost S θ ∧ D.cost S θ ≤ D.optCost θ x
      + ((θ / (exp (θ * s) - 1) * S'.occ D.O (D.cκ (D.policy ((model hE).Zopt θ)))
          (D.klPolicies ((model hE).Zopt θ) (Z 0)) : ℝ) : EReal) := by
  refine ⟨iInf₂_le_of_le _ inferInstance (iInf_le _ S), ?_⟩
  have h := error_bound (τ' := fun _ ↦ 0) hE hK hZ (fun s _ ↦ hasDerivWithinAt_const s _ _)
    (fun _ _ _ _ _ ↦ le_rfl) hθ.le hs hθ hx S S'
  rwa [ExitModel.weight_const hθ.ne', ExitModel.excess_const, zero_div, zero_mul, add_zero,
    one_div_div] at h

include hK in
/-- **Theorem 2.7**, general action spaces. The constant `C` depends on `Z₀`, but not on the
scheduler, on `θ`, `s` or `x`. -/
theorem explicit_error_bound (Z₀ : Bb (D.O × A)) : ∃ C > 0, ∀ (τ τ' : ℝ → ℝ)
    (Z : ℝ → Bb (D.O × A)), (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) →
    (∀ s ∈ Ici (0 : ℝ), 0 < τ s) → AntitoneOn τ (Ici 0) → Z 0 = Z₀ → IsFlow hE τ Z →
    ∀ s > 0, ∀ θ > 0, ∀ x ∈ D.O, ∀ S : D.State (D.policy (Z s)) x,
      D.cost S (τ s) ≤ D.optCost θ x
        + ((C / θ * ((1 + θ) / weight τ s + excess τ θ s / weight τ s) : ℝ) : EReal) := by
  obtain ⟨C, hC, h⟩ := (model hE).exists_bound Z₀
  refine ⟨C, hC, fun τ τ' Z hτ hτ0 hτ' hZ0 hZ s hs θ hθ x hx S ↦ ?_⟩
  rw [cost_policy (hE := hE) hK hx (hτ0 s hs.le).le S, optCost_eq (hE := hE) hK hx hθ]
  exact_mod_cast sub_le_iff_le_add'.1 (h τ τ' Z hτ hτ' hZ0 hZ s hs θ hθ ⟨x, hx⟩)

include hK in
/-- **Theorem 2.7**, finite action spaces. The reference measure is arbitrary. -/
theorem explicit_error_bound_finite [Finite A] [MeasurableSingletonClass A] (Z₀ : Bb (D.O × A)) :
    ∃ C > 0, ∀ (τ τ' : ℝ → ℝ)
    (Z : ℝ → Bb (D.O × A)), (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt τ (τ' s) (Ici 0) s) →
    (∀ s ∈ Ici (0 : ℝ), 0 < τ s) → AntitoneOn τ (Ici 0) → Z 0 = Z₀ → IsFlow hE τ Z →
    ∀ s > 0, ∀ θ > 0, ∀ x ∈ D.O, ∀ S : D.State (D.policy (Z s)) x,
      D.cost S (τ s) ≤ D.optCost θ x
        + ((C * (1 / weight τ s + excess τ θ s / weight τ s) : ℝ) : EReal) := by
  obtain ⟨C, hC, h⟩ := (model hE).exists_bound_of_finite Z₀
  refine ⟨C, hC, fun τ τ' Z hτ hτ0 hτ' hZ0 hZ s hs θ hθ x hx S ↦ ?_⟩
  rw [cost_policy (hE := hE) hK hx (hτ0 s hs.le).le S, optCost_eq (hE := hE) hK hx hθ]
  exact_mod_cast sub_le_iff_le_add'.1 (h τ τ' Z hτ hτ' hZ0 hZ s hs θ hθ ⟨x, hx⟩)

end regularised

/-! ### The unregularised problem -/

section unregularised

variable [TopologicalSpace A] [SeparableSpace A]

variable (D) in
/-- Assumption 2.9: the coefficients are continuous in the action, and sets of full measure are
dense. The compactness of `A` is not needed. -/
structure ActionRegular : Prop where
  continuous_b : ∀ x ∈ D.O, Continuous fun a ↦ D.b (x, a)
  continuous_c : ∀ x ∈ D.O, Continuous fun a ↦ D.c (x, a)
  continuous_f : ∀ x ∈ D.O, Continuous fun a ↦ D.f (x, a)
  dense : ∀ C : Set A, MeasurableSet C → D.μ C = 1 → Dense C

omit [MeasurableSpace.CountablyGenerated A] [SeparableSpace A] in
lemma ActionRegular.isCont (h : D.ActionRegular) : (model hE).IsCont where
  ℓ u x := by
    have h1 : Continuous fun a ↦ ⟪D.b (x, a), u.2 (incl D.O x)⟫ - D.c (x, a) * u.1 (incl D.O x) :=
      ((h.continuous_b x x.2).inner continuous_const).sub
        ((h.continuous_c x x.2).mul continuous_const)
    exact h1
  f x := h.continuous_f x x.2

omit [MeasurableSpace.CountablyGenerated A] [SeparableSpace A] in
lemma ActionRegular.isOpenPosMeasure [OpensMeasurableSpace A] (h : D.ActionRegular) :
    D.μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 ↦ ?_⟩
  have h1 : D.μ Uᶜ = 1 := (prob_compl_eq_one_iff hU.measurableSet).2 h0
  have h2 := (h.dense _ hU.measurableSet.compl h1).closure_eq
  rw [hU.isClosed_compl.closure_eq, compl_univ_iff] at h2
  exact hne.ne_empty h2

omit [MeasurableSpace.CountablyGenerated A] [SeparableSpace A] in
lemma ActionRegular.mass_pos [OpensMeasurableSpace A] [Finite A] [T1Space A]
    (h : D.ActionRegular) (a : A) : 0 < D.μ.real {a} := by
  have := h.isOpenPosMeasure
  exact ENNReal.toReal_pos ((isOpen_discrete {a}).measure_pos D.μ ⟨a, rfl⟩).ne' (measure_ne_top _ _)

omit [MeasurableSpace.CountablyGenerated A] [TopologicalSpace A] [SeparableSpace A] in
lemma nonempty_action (D : ControlProblem d d' A) : Nonempty A := nonempty_of_isProbabilityMeasure D.μ

/-- **Theorem 2.11**, first part. For the uniform distribution on a finite set,
`0 ≤ H_τ - H ≤ τ ln N`. Here `q a = b(x, a)·p - c(x, a) u + f(x, a)`. -/
theorem hamiltonian_finite {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure A} [IsProbabilityMeasure μ]
    (hμ : ∀ a, μ.real {a} = 1 / Fintype.card A) (q : A → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ -τ * log (∫ a, exp (-τ⁻¹ * q a) ∂μ) - ⨅ a, q a ∧
      -τ * log (∫ a, exp (-τ⁻¹ * q a) ∂μ) - ⨅ a, q a ≤ log (Fintype.card A) * τ := by
  have hq : IsBdd q := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun a ↦ |q a|).bddAbove
    exact ⟨measurable_of_finite q, B, fun a ↦ hB ⟨a, rfl⟩⟩
  have hbdd : BddBelow (range q) := (Set.finite_range q).bddBelow
  refine ⟨sub_nonneg.2 (le_softmin hτ hq fun a ↦ ciInf_le hbdd a), ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := q)
  have hN : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h := softmin_le_atom (μ := μ) (a := a) hτ hq (by rw [hμ]; positivity)
  rw [hμ, one_div_one_div] at h
  rw [← ha]
  have h' : -τ * log (∫ a, exp (-τ⁻¹ * q a) ∂μ) ≤ q a + τ * log (Fintype.card A) := h
  linarith

variable (hA : D.ActionRegular)

omit [MeasurableSpace.CountablyGenerated A] in
/-- The meaning of `ExitModel.bias`: it is `H_τ - H` along `v*_0`. -/
theorem bias_apply [Nonempty A] (hA : D.ActionRegular) {h : D.O → A → ℝ}
    (hh : ∀ x a, h x a = ⟪D.b (x, a), (model hE).Vopt₀.2 (incl D.O x)⟫
      - D.c (x, a) * (model hE).Vopt₀.1 (incl D.O x) + D.f (x, a)) (τ : ℝ) (x : D.O) :
    (model hE).bias τ x = -τ * log (∫ a, exp (-τ⁻¹ * h x a) ∂D.μ) - ⨅ a, h x a := by
  have h1 : (fun a ↦ h x a) = fun a ↦ (model hE).q (model hE).Vopt₀ (x, a) := funext (hh x)
  rw [ExitModel.bias, Bb.sub_apply, hmin_apply ((hA.isCont hE).q _ x)]
  simp only [h1]
  rfl

omit [MeasurableSpace.CountablyGenerated A] in
/-- The HJB equation (29) of the unregularised problem. -/
theorem isHJB₀_iff [Nonempty A] (hA : D.ActionRegular) (u : Jet D.O) :
    (model hE).IsHJB₀ u ↔ (∃ D2, IsW2p D.p u D2 ∧ ∀ᵐ x : D.O ∂leb D.O, halfTr D.σ x (D2 x)
      + ⨅ a, (⟪D.b (x, a), u.2 (incl D.O x)⟫ - D.c (x, a) * u.1 (incl D.O x) + D.f (x, a)) = 0) ∧
      ∀ x : closure D.O, (x : Eu d) ∈ frontier D.O → u.1 x = D.g.1 x := by
  refine (solves_iff hE _ u).trans ?_
  refine and_congr_left' (exists_congr fun D2 ↦ and_congr_right' ?_)
  refine eventually_congr (.of_forall fun y ↦ ?_)
  rw [hmin_apply ((hA.isCont hE).q u y)]
  rfl

include hK hA in
/-- **Theorem 2.10**, first part: the unregularised HJB equation has exactly one solution in
`W^{2,p}(O)`, and it is the optimal value function. -/
theorem verification_unregularised [Nonempty A] : ∃ u : Jet D.O, (model hE).IsHJB₀ u ∧
    (∀ u', (model hE).IsHJB₀ u' → u' = u) ∧
    ∀ (x) (hx : x ∈ D.O), D.optCost 0 x = (u.1 (incl D.O ⟨x, hx⟩) : EReal) :=
  ⟨(model hE).Vopt₀, (model hE).isHJB₀_Vopt₀, fun _ hu' ↦
    (model hE).existsUnique_isHJB₀.unique hu' (model hE).isHJB₀_Vopt₀,
    fun _ hx ↦ optCost_zero_eq hK (hA.isCont hE) hx⟩

include hK hA in
/-- **Theorem 2.10**, second part: `v*_0 ≤ v^{π*_τ}_0 ≤ v*_τ ≤ v*_0 + C ‖H_τ - H‖_{L^p}`, where the
Hamiltonians are evaluated along `v*_0`, and `H_τ - H ≥ 0`. -/
theorem regularisation_bias [Nonempty A] : ∃ C ≥ 0, ∀ τ > 0,
    (∀ x, 0 ≤ (model hE).bias τ x) ∧
    ∀ x ∈ D.O, ∀ S : D.State (D.policy ((model hE).Zopt τ)) x,
      D.optCost 0 x ≤ D.cost S 0 ∧ D.cost S 0 ≤ D.optCost τ x ∧
      D.optCost τ x ≤ D.optCost 0 x
        + ((C * (eLpNorm ((model hE).bias τ) D.p (leb D.O)).toReal : ℝ) : EReal) := by
  set M := model hE
  have hc := hA.isCont hE
  refine ⟨‖M.ev‖ * M.C, mul_nonneg (norm_nonneg _) M.C_nonneg, fun τ hτ ↦
    ⟨ExitModel.bias_nonneg hc hτ, fun x hx S ↦ ⟨iInf₂_le_of_le _ inferInstance (iInf_le _ S), ?_, ?_⟩⟩⟩
  · rw [cost_policy_zero (hE := hE) hK hx S, optCost_eq (hE := hE) hK hx hτ]
    exact_mod_cast (ExitModel.ev_V_Zopt_le hc hτ ⟨x, hx⟩).2
  · rw [optCost_eq (hE := hE) hK hx hτ, optCost_zero_eq (hE := hE) hK hc hx,
      ← Bb.norm_toLp D.p (leb D.O)]
    have h1 : M.ev (M.Vopt τ) ⟨x, hx⟩ - M.ev M.Vopt₀ ⟨x, hx⟩
        ≤ ‖M.ev‖ * M.C * ‖Bb.toLp D.p (leb D.O) (M.bias τ)‖ := by
      rw [← Bb.sub_apply, ← map_sub, mul_assoc]
      exact (Bb.apply_le _ _).trans ((M.ev.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ExitModel.norm_Vopt_sub_le hτ) (norm_nonneg _)))
    exact_mod_cast sub_le_iff_le_add'.1 h1

omit [MeasurableSpace.CountablyGenerated A] in
include hA in
/-- **Theorem 2.10**, third part: `‖H_τ - H‖_{L^p} → 0` as `τ → 0`, along `v*_0`. -/
theorem tendsto_bias [Nonempty A] [OpensMeasurableSpace A] :
    Tendsto (fun τ ↦ (eLpNorm ((model hE).bias τ) D.p (leb D.O)).toReal) (𝓝[>] 0) (𝓝 0) := by
  have : (model hE).μ.IsOpenPosMeasure := hA.isOpenPosMeasure
  have h := (ExitModel.tendsto_bias (hA.isCont hE) D.p_ne_top).norm
  rw [norm_zero] at h
  exact h.congr fun τ ↦ Bb.norm_toLp D.p (leb D.O) _

include hK hA in
/-- **Theorem 2.10**, fourth part: `v^{π*_τ}_0 → v*_0` uniformly as `τ → 0`. -/
theorem optimal_policies_converge [OpensMeasurableSpace A] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ D.O, ∀ S : D.State (D.policy ((model hE).Zopt τ)) x,
      D.optCost 0 x ≤ D.cost S 0 ∧ D.cost S 0 ≤ D.optCost 0 x + (ε : EReal) := by
  have := D.nonempty_action
  obtain ⟨C, hC, h⟩ := regularisation_bias hE hK hA
  have h1 := (tendsto_bias hE hA).const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds hε), self_mem_nhdsWithin] with τ h2 hτ x hx S
  obtain ⟨h3, h4, h5⟩ := (h τ hτ).2 x hx S
  refine ⟨h3, h4.trans (h5.trans ?_)⟩
  gcongr

section rates

include hK hA

lemma cost_bounds [Nonempty A] (hx : x ∈ D.O) {Z : Bb (D.O × A)} (S : D.State (D.policy Z) x) {C : ℝ}
    (h : (model hE).ev ((model hE).V (gibbs (model hE).μ Z) 0) ⟨x, hx⟩
      - (model hE).ev (model hE).Vopt₀ ⟨x, hx⟩ ≤ C) :
    D.optCost 0 x ≤ D.cost S 0 ∧ D.cost S 0 ≤ D.optCost 0 x + (C : EReal) := by
  refine ⟨iInf₂_le_of_le _ inferInstance (iInf_le _ S), ?_⟩
  rw [cost_policy_zero (hE := hE) hK hx S, optCost_zero_eq (hE := hE) hK (hA.isCont hE) hx]
  exact_mod_cast sub_le_iff_le_add'.1 h

/-- **Theorem 2.11.** Finite action spaces, constant scheduler `1/S`: the error is `O(1/S)`. The
reference measure can be any probability measure satisfying Assumption 2.9. -/
theorem rate_finite_const [OpensMeasurableSpace A] [Finite A] [T1Space A]
    [MeasurableSingletonClass A] (Z₀ : Bb (D.O × A)) :
    ∃ C ≥ 0, ∀ T > 1, ∀ Z : ℝ → Bb (D.O × A), Z 0 = Z₀ → IsFlow hE (fun _ ↦ 1 / T) Z →
      ∀ s ≥ T, ∀ x ∈ D.O, ∀ S : D.State (D.policy (Z s)) x,
        D.optCost 0 x ≤ D.cost S 0 ∧ D.cost S 0 ≤ D.optCost 0 x + ((C / T : ℝ) : EReal) := by
  have := D.nonempty_action
  obtain ⟨C, hC, h⟩ := ExitModel.exists_rate_finite_const (hA.isCont hE) hA.mass_pos Z₀
  exact ⟨C, hC, fun T hT Z hZ0 hZ s hs x hx S ↦
    cost_bounds hE hK hA hx S (h T hT Z hZ0 hZ s hs ⟨x, hx⟩).2⟩

/-- **Theorem 2.13.** General action spaces under Assumption 2.12, constant scheduler
`ln(T+1)/T`: the error is `O((ln T)^{α+1}/T)`. -/
theorem rate_const [Nonempty A] {α : ℝ} (hα : 0 ≤ α) (hrate : (model hE).BiasRate α)
    (Z₀ : Bb (D.O × A)) :
    ∃ C ≥ 0, ∃ T₀ > 1, ∀ T ≥ T₀, ∀ Z : ℝ → Bb (D.O × A), Z 0 = Z₀ →
      IsFlow hE (fun _ ↦ log (T + 1) / T) Z →
      ∀ s ≥ T, ∀ x ∈ D.O, ∀ S : D.State (D.policy (Z s)) x,
        D.optCost 0 x ≤ D.cost S 0 ∧
          D.cost S 0 ≤ D.optCost 0 x + ((C * (log T ^ (α + 1) / T) : ℝ) : EReal) := by
  obtain ⟨C, hC, T₀, hT₀, h⟩ := ExitModel.exists_rate_const (hA.isCont hE) hα hrate Z₀
  exact ⟨C, hC, T₀, hT₀, fun T hT Z hZ0 hZ s hs x hx S ↦
    cost_bounds hE hK hA hx S (h T hT Z hZ0 hZ s hs ⟨x, hx⟩).2⟩

/-- **Theorem 2.16.** Finite action spaces, annealed scheduler `1/(1+s)`: the error is `O(1/s)`. -/
theorem rate_finite_anneal [OpensMeasurableSpace A] [Finite A] [T1Space A]
    [MeasurableSingletonClass A] (Z₀ : Bb (D.O × A)) :
    ∃ C > 0, ∀ Z : ℝ → Bb (D.O × A), Z 0 = Z₀ → IsFlow hE (fun s ↦ 1 / (1 + s)) Z →
      ∀ s > 1, ∀ x ∈ D.O, ∀ S : D.State (D.policy (Z s)) x,
        D.optCost 0 x ≤ D.cost S 0 ∧ D.cost S 0 ≤ D.optCost 0 x + ((C / s : ℝ) : EReal) := by
  have := D.nonempty_action
  obtain ⟨C, hC, h⟩ := ExitModel.exists_rate_finite_anneal (hA.isCont hE) hA.mass_pos Z₀
  exact ⟨C, hC, fun Z hZ0 hZ s hs x hx S ↦
    cost_bounds hE hK hA hx S (h Z hZ0 hZ s hs ⟨x, hx⟩).2⟩

/-- **Theorem 2.17**, first part. General action spaces, annealed scheduler `1/√(1+s)`:
convergence, uniformly in `x`. -/
theorem anneal_converges [OpensMeasurableSpace A] {Z : ℝ → Bb (D.O × A)}
    (hZ : IsFlow hE (fun s ↦ 1 / √(1 + s)) Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ x ∈ D.O, ∀ S : D.State (D.policy (Z s)) x,
      D.optCost 0 x ≤ D.cost S 0 ∧ D.cost S 0 ≤ D.optCost 0 x + (ε : EReal) := by
  have := D.nonempty_action
  have : (model hE).μ.IsOpenPosMeasure := hA.isOpenPosMeasure
  have h := tendsto_iff_norm_sub_tendsto_zero.1
    (ExitModel.tendsto_anneal (hA.isCont hE) D.p_ne_top hZ)
  filter_upwards [h.eventually (ge_mem_nhds hε)] with s hs x hx S
  refine cost_bounds hE hK hA hx S (le_trans ?_ hs)
  rw [← Bb.sub_apply]; exact Bb.apply_le _ _

/-- **Theorem 2.17**, second part. Under Assumption 2.12 the error is `O((ln s)^α/√s)`. -/
theorem rate_anneal [Nonempty A] {α : ℝ} (hα : 0 ≤ α) (hrate : (model hE).BiasRate α)
    (Z₀ : Bb (D.O × A)) :
    ∃ C > 0, ∀ Z : ℝ → Bb (D.O × A), Z 0 = Z₀ → IsFlow hE (fun s ↦ 1 / √(1 + s)) Z →
      ∀ s ≥ 2, ∀ x ∈ D.O, ∀ S : D.State (D.policy (Z s)) x,
        D.optCost 0 x ≤ D.cost S 0 ∧
          D.cost S 0 ≤ D.optCost 0 x + ((C * log s ^ α / √s : ℝ) : EReal) := by
  obtain ⟨C, hC, h⟩ := ExitModel.exists_rate_anneal (hA.isCont hE) hα hrate Z₀
  exact ⟨C, hC, fun Z hZ0 hZ s hs x hx S ↦
    cost_bounds hE hK hA hx S (h Z hZ0 hZ s hs ⟨x, hx⟩).2⟩

end rates

end unregularised

/-! ### Sufficient conditions for Assumption 2.12 -/

section laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Proposition 2.14.** `A = K` is a convex compact set with the uniform distribution. For all
`x ∈ O`, the function `h(x, a) = b·Dv*_0 - c v*_0 + f` has a minimiser in the interior of `K` and is
twice differentiable in `a`, with second derivative continuous on `Ō × K`. Then Assumption 2.12
holds with `α = 1`. The minimiser need not be unique. -/
theorem biasRate_of_interior_min (ν : Measure E) [ν.IsAddHaarMeasure] {K : Set E} [Nonempty K]
    (hKc : Convex ℝ K) (hKk : IsCompact K) (hν : ν K ≠ 0) {D : ControlProblem d d' K}
    (hE : EllipticTheory D.O D.σ D.p) (hμ : D.μ.map Subtype.val = ν[|K]) {h : Eu d → E → ℝ}
    (hh : ∀ (x : D.O) (a : K), (model hE).q (model hE).Vopt₀ (x, a) = h x a)
    {h' : Eu d → E → E →L[ℝ] ℝ} {h'' : Eu d → E → E →L[ℝ] E →L[ℝ] ℝ}
    (h1 : ∀ x ∈ D.O, ∀ a ∈ K, HasFDerivWithinAt (h x) (h' x a) K a)
    (h2 : ∀ x ∈ D.O, ∀ a ∈ K, HasFDerivWithinAt (h' x) (h'' x a) K a)
    (hcont : ContinuousOn (fun y : Eu d × E ↦ h'' y.1 y.2) (closure D.O ×ˢ K))
    (hmin : ∀ x ∈ D.O, ∃ a₀ ∈ interior K, IsMinOn (h x) K a₀) : (model hE).BiasRate 1 := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ y ∈ closure D.O ×ˢ K, ‖h'' y.1 y.2‖ ≤ B := by
    have hn : Continuous fun T : E →L[ℝ] E →L[ℝ] ℝ ↦ ‖T‖ :=
      continuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)
    obtain ⟨B, hB⟩ := (D.bounded_O.out.isCompact_closure.prod hKk).bddAbove_image
      (hn.comp_continuousOn hcont)
    exact ⟨B, fun y hy ↦ hB (mem_image_of_mem _ hy)⟩
  refine ExitModel.biasRate_of_lipschitz (L := Real.toNNReal B * Real.toNNReal (Metric.diam K)) ν
    hKc hKk hν hμ fun x ↦ ?_
  obtain ⟨a₀, ha₀, hmin⟩ := hmin x x.2
  have ha₀K := interior_subset ha₀
  have h3 : h' x a₀ = 0 :=
    (hmin.isLocalMin (mem_interior_iff_mem_nhds.1 ha₀)).hasFDerivAt_eq_zero
      ((h1 x x.2 a₀ ha₀K).hasFDerivAt (mem_interior_iff_mem_nhds.1 ha₀))
  have h4 := lipschitzOnWith_of_hessian_le (B := Real.toNNReal B) hKc hKk.isBounded (h1 x x.2)
    (h2 x x.2) (fun a ha ↦ by
      rw [← NNReal.coe_le_coe]
      exact (hB (x, a) ⟨subset_closure x.2, ha⟩).trans (Real.le_coe_toNNReal B)) ha₀K h3
  refine LipschitzWith.of_dist_le_mul fun a a' ↦ ?_
  rw [hh, hh]
  exact h4.dist_le_mul a a.2 a' a'.2

/-- **Proposition 2.15.** `A = [α, β]` with the uniform distribution, `b` and `c` are affine in the
action and `f` is quadratic. Then Assumption 2.12 holds with `α = 1`. No sign of the coefficient
`f₂` of `a²` is needed. -/
theorem biasRate_of_linear_quadratic {α β : ℝ} (hαβ : α < β) [Nonempty (Icc α β)]
    {D : ControlProblem d d' (Icc α β)}
    (hE : EllipticTheory D.O D.σ D.p) (hμ : D.μ.map Subtype.val = volume[|Icc α β])
    {b₀ b₁ : Eu d → Eu d} {c₀ c₁ f₀ f₁ f₂ : Eu d → ℝ} {B : ℝ}
    (hb : ∀ (x : D.O) (a : Icc α β), D.b (x, a) = b₀ x + (a : ℝ) • b₁ x)
    (hc : ∀ (x : D.O) (a : Icc α β), D.c (x, a) = c₀ x + c₁ x * a)
    (hf : ∀ (x : D.O) (a : Icc α β), D.f (x, a) = f₀ x + f₁ x * a + f₂ x * (a : ℝ) ^ 2)
    (hb₁ : ∀ x, ‖b₁ x‖ ≤ B) (hc₁ : ∀ x, |c₁ x| ≤ B) (hf₁ : ∀ x, |f₁ x| ≤ B)
    (hf₂ : ∀ x, |f₂ x| ≤ B) : (model hE).BiasRate 1 := by
  set u := (model hE).Vopt₀
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb₁ 0)
  set R := max |α| |β|
  have hR : ∀ a : Icc α β, |(a : ℝ)| ≤ R := fun a ↦ abs_le_max_abs_abs a.2.1 a.2.2
  have hR0 : 0 ≤ R := (abs_nonneg α).trans (le_max_left _ _)
  have hL0 : 0 ≤ B * ‖u.2‖ + B * ‖u.1‖ + B + B * (2 * R) := by positivity
  refine ExitModel.biasRate_of_lipschitz
    (L := Real.toNNReal (B * ‖u.2‖ + B * ‖u.1‖ + B + B * (2 * R))) volume
    (convex_Icc α β) isCompact_Icc (by simpa using hαβ) hμ fun x ↦ ?_
  refine LipschitzWith.of_dist_le_mul fun a a' ↦ ?_
  have h1 : (model hE).q u (x, a) - (model hE).q u (x, a')
      = (⟪b₁ x, u.2 (incl D.O x)⟫ - c₁ x * u.1 (incl D.O x) + f₁ x + f₂ x * (a + a'))
        * ((a : ℝ) - a') := by
    change (⟪D.b (x, a), u.2 (incl D.O x)⟫ - D.c (x, a) * u.1 (incl D.O x) + D.f (x, a))
      - (⟪D.b (x, a'), u.2 (incl D.O x)⟫ - D.c (x, a') * u.1 (incl D.O x) + D.f (x, a')) = _
    rw [hb, hb, hc, hc, hf, hf, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    ring
  rw [Real.dist_eq, h1, abs_mul, Real.coe_toNNReal _ hL0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have e1 : |⟪b₁ x, u.2 (incl D.O x)⟫| ≤ B * ‖u.2‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hb₁ _) (u.2.norm_coe_le_norm _) (norm_nonneg _) hB)
  have e2 : |c₁ x * u.1 (incl D.O x)| ≤ B * ‖u.1‖ := by
    rw [abs_mul]; exact mul_le_mul (hc₁ _) (u.1.norm_coe_le_norm _) (abs_nonneg _) hB
  have e3 : |f₂ x * ((a : ℝ) + a')| ≤ B * (2 * R) := by
    rw [abs_mul]
    refine mul_le_mul (hf₂ _) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hB
    linarith [hR a, hR a']
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add e1 e2)) (hf₁ _))) e3)

end laplace

end ControlProblem

end EntropyAnnealing
