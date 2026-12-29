module

public import EntropyAnnealing.Policy

/-!
# The abstract exit time problem

`ExitModel` collects what the convergence analysis uses about the linear Dirichlet problems
`½ tr(σσᵀ D²w) + ∫ (b(·, a)·Dw - c(·, a) w) κ(da | ·) + h = 0` in `O`, `w = 0` on `∂O`,
namely solvability in `W^{2,p}(O)` for `h ∈ L^p(O)`, the a priori estimate and the weak maximum
principle, uniformly in the policy `κ`. The file `Analytic.lean` constructs such a model from the
coefficients of the control problem.

* `ExitModel.G κ`: the solution operator, `(G κ h)(x) = 𝔼 ∫₀^τ Γ_t h(X_t) dt`.
* `ExitModel.sub_eq_G`: the linearisation argument used throughout.
* `ExitModel.U κ h`, `ExitModel.V κ r`: the solution of the on-policy Bellman equation with
  additional cost `h ∈ L^p` or `r ∈ B_b`.
* `ExitModel.V_sub_V`: the performance difference lemma (Lemma 3.2 of the paper).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace EntropyAnnealing

/-- The analytic data of the exit time problem. `X` is the domain `O`, `A` the action space and
`J` the space `C¹(Ō)`, whose elements are thought of as pairs `(u, Du)`. -/
structure ExitModel (X A J : Type*) [MeasurableSpace X] [MeasurableSpace A]
    [NormedAddCommGroup J] [NormedSpace ℝ J] where
  /-- Lebesgue measure on `O` -/
  ν : Measure X
  [finite_ν : IsFiniteMeasure ν]
  /-- the exponent `p*` -/
  p : ℝ≥0∞
  [one_le_p : Fact (1 ≤ p)]
  /-- the reference measure -/
  μ : Measure A
  [prob_μ : IsProbabilityMeasure μ]
  /-- `u ↦ u` -/
  ev : J →L[ℝ] Bb X
  /-- `u ↦ b·Du - c u`, the operator `\bar L` of the paper -/
  ℓ : J →L[ℝ] Bb (X × A)
  /-- the running cost -/
  f : Bb (X × A)
  /-- the pairs `(h, w)` with `w ∈ W^{2,p}(O)`, `½ tr(σσᵀ D²w) + h = 0` a.e. and `w = 0` on `∂O` -/
  dom : Submodule ℝ (Lp ℝ p ν × J)
  /-- the pair `(h, g)` with `½ tr(σσᵀ D²g) + h = 0` a.e., where `g` is the terminal cost -/
  g : Lp ℝ p ν × J
  /-- the constant in the a priori estimate -/
  C : ℝ
  C_nonneg : 0 ≤ C
  exists_sol : ∀ (κ : Kernel X A) [IsMarkovKernel κ] (h : Lp ℝ p ν),
    ∃ w, (h + Bb.toLp p ν (avg κ (ℓ w)), w) ∈ dom
  bound : ∀ (κ : Kernel X A) [IsMarkovKernel κ] (h : Lp ℝ p ν) (w : J),
    (h + Bb.toLp p ν (avg κ (ℓ w)), w) ∈ dom → ‖w‖ ≤ C * ‖h‖
  nonneg : ∀ (κ : Kernel X A) [IsMarkovKernel κ] (h : Lp ℝ p ν) (w : J),
    (h + Bb.toLp p ν (avg κ (ℓ w)), w) ∈ dom → 0 ≤ h → ∀ x, 0 ≤ ev w x

namespace ExitModel

attribute [instance] finite_ν one_le_p prob_μ

variable {X A J : Type*} [MeasurableSpace X] [MeasurableSpace A] [NormedAddCommGroup J]
  [NormedSpace ℝ J] (M : ExitModel X A J)

/-! ### The solution operator -/

section G

variable (κ : Kernel X A) [IsMarkovKernel κ]

lemma sol_unique {h : Lp ℝ M.p M.ν} {w w' : J}
    (hw : (h + Bb.toLp M.p M.ν (avg κ (M.ℓ w)), w) ∈ M.dom)
    (hw' : (h + Bb.toLp M.p M.ν (avg κ (M.ℓ w')), w') ∈ M.dom) : w = w' := by
  have := M.bound κ 0 (w - w') (by
    convert M.dom.sub_mem hw hw' using 1
    simp only [map_sub, zero_add, Prod.mk_sub_mk, add_sub_add_left_eq_sub])
  rw [norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The solution operator of the Dirichlet problem for the policy `κ`. -/
def G : Lp ℝ M.p M.ν →L[ℝ] J :=
  LinearMap.mkContinuous
    { toFun h := (M.exists_sol κ h).choose
      map_add' h h' := by
        refine M.sol_unique κ (h := h + h') (M.exists_sol κ (h + h')).choose_spec ?_
        convert M.dom.add_mem (M.exists_sol κ h).choose_spec (M.exists_sol κ h').choose_spec
          using 1
        simp only [map_add, Prod.mk_add_mk]
        congr 1; abel
      map_smul' r h := by
        refine M.sol_unique κ (h := r • h) (M.exists_sol κ (r • h)).choose_spec ?_
        convert M.dom.smul_mem r (M.exists_sol κ h).choose_spec using 1
        simp only [map_smul, Prod.smul_mk, smul_add, RingHom.id_apply] }
    M.C fun h ↦ M.bound κ h _ (M.exists_sol κ h).choose_spec

lemma G_spec (h : Lp ℝ M.p M.ν) :
    (h + Bb.toLp M.p M.ν (avg κ (M.ℓ (M.G κ h))), M.G κ h) ∈ M.dom :=
  (M.exists_sol κ h).choose_spec

lemma eq_G {h : Lp ℝ M.p M.ν} {w : J}
    (hw : (h + Bb.toLp M.p M.ν (avg κ (M.ℓ w)), w) ∈ M.dom) : w = M.G κ h :=
  M.sol_unique κ hw (M.G_spec κ h)

lemma norm_G_le : ‖M.G κ‖ ≤ M.C := LinearMap.mkContinuous_norm_le _ M.C_nonneg _

lemma norm_G_apply_le (h : Lp ℝ M.p M.ν) : ‖M.G κ h‖ ≤ M.C * ‖h‖ :=
  M.bound κ h _ (M.G_spec κ h)

/-- The constant `C ν(O)^{1/p}`. -/
def K : ℝ := M.C * ‖Bb.toLp M.p M.ν‖

lemma K_nonneg : 0 ≤ M.K := mul_nonneg M.C_nonneg (norm_nonneg _)

/-- `E κ r (x) = 𝔼 ∫₀^τ Γ_t r(X_t) dt` for a bounded cost `r`. -/
def E : Bb X →L[ℝ] Bb X := M.ev.comp ((M.G κ).comp (Bb.toLp M.p M.ν))

lemma E_apply (r : Bb X) : M.E κ r = M.ev (M.G κ (Bb.toLp M.p M.ν r)) := rfl

lemma norm_G_toLp_le (r : Bb X) : ‖M.G κ (Bb.toLp M.p M.ν r)‖ ≤ M.K * ‖r‖ :=
  (M.norm_G_apply_le κ _).trans (by
    rw [K, mul_assoc]; exact mul_le_mul_of_nonneg_left ((Bb.toLp M.p M.ν).le_opNorm r) M.C_nonneg)

/-- The constant `‖ev‖ C ν(O)^{1/p}`, a bound for `𝔼 τ`. -/
def K' : ℝ := ‖M.ev‖ * M.K

lemma K'_nonneg : 0 ≤ M.K' := mul_nonneg (norm_nonneg _) M.K_nonneg

lemma norm_E_le (r : Bb X) : ‖M.E κ r‖ ≤ M.K' * ‖r‖ :=
  (M.ev.le_opNorm _).trans (by
    rw [K', mul_assoc]; exact mul_le_mul_of_nonneg_left (M.norm_G_toLp_le κ r) (norm_nonneg _))

lemma E_nonneg {r : Bb X} (hr : ∀ x, 0 ≤ r x) (x : X) : 0 ≤ M.E κ r x :=
  M.nonneg κ _ _ (M.G_spec κ _) (Bb.toLp_nonneg M.p M.ν hr) x

lemma E_mono {r r' : Bb X} (h : ∀ x, r x ≤ r' x) (x : X) : M.E κ r x ≤ M.E κ r' x := by
  have := M.E_nonneg κ (r := r' - r) (fun x ↦ sub_nonneg.2 (h x)) x
  rwa [map_sub, Bb.sub_apply, sub_nonneg] at this

end G

/-! ### The inhomogeneous boundary condition -/

/-- `½ tr(σσᵀ D²u) + h = 0` a.e. in `O` and `u = g` on `∂O`. -/
def Solves (h : Lp ℝ M.p M.ν) (u : J) : Prop := (h, u) - M.g ∈ M.dom

/-- `q u (x, a) = b(x, a)·Du(x) - c(x, a) u(x) + f(x, a)`. -/
def q (u : J) : Bb (X × A) := M.ℓ u + M.f

lemma q_sub (u u' : J) : M.q u - M.q u' = M.ℓ (u - u') := by simp [q]

lemma norm_q_sub_le (u u' : J) : ‖M.q u - M.q u'‖ ≤ ‖M.ℓ‖ * ‖u - u'‖ := by
  rw [q_sub]; exact M.ℓ.le_opNorm _

variable {M}

/-- If `u` and `u'` have the same boundary values and solve equations with nonlinearities whose
difference is `∫ (b·D(u - u') - c (u - u')) dκ + e` for some policy `κ`, then `u - u' = G κ e`. -/
theorem sub_eq_G_Lp (κ : Kernel X A) [IsMarkovKernel κ] {h h' e : Lp ℝ M.p M.ν} {u u' : J}
    (hu : M.Solves h u) (hu' : M.Solves h' u')
    (he : h - h' = Bb.toLp M.p M.ν (avg κ (M.ℓ (u - u'))) + e) : u - u' = M.G κ e := by
  refine M.eq_G κ ?_
  convert M.dom.sub_mem hu hu' using 1
  rw [sub_sub_sub_cancel_right, Prod.mk_sub_mk, he, add_comm]

theorem sub_eq_G (κ : Kernel X A) [IsMarkovKernel κ] {m m' e : Bb X} {u u' : J}
    (hu : M.Solves (Bb.toLp M.p M.ν m) u) (hu' : M.Solves (Bb.toLp M.p M.ν m') u')
    (he : m - m' = avg κ (M.ℓ (u - u')) + e) : u - u' = M.G κ (Bb.toLp M.p M.ν e) :=
  sub_eq_G_Lp κ hu hu' (by rw [← map_sub, he, map_add])

variable (M)

/-! ### Value functions -/

/-- The solution of `½ tr(σσᵀ D²u) + ∫ (b·Du - c u + f) dκ + h = 0` in `O`, `u = g` on `∂O`. -/
def U (κ : Kernel X A) [IsMarkovKernel κ] (h : Lp ℝ M.p M.ν) : J :=
  M.g.2 + M.G κ (h + Bb.toLp M.p M.ν (avg κ (M.q M.g.2)) - M.g.1)

lemma solves_U (κ : Kernel X A) [IsMarkovKernel κ] (h : Lp ℝ M.p M.ν) :
    M.Solves (h + Bb.toLp M.p M.ν (avg κ (M.q (M.U κ h)))) (M.U κ h) := by
  set h' := h + Bb.toLp M.p M.ν (avg κ (M.q M.g.2)) - M.g.1 with hh'
  have h2 : M.U κ h = M.g.2 + M.G κ h' := rfl
  have h1 : M.q (M.U κ h) = M.q M.g.2 + M.ℓ (M.G κ h') := by
    simp only [q, h2, map_add]; abel
  rw [Solves]
  convert M.G_spec κ h' using 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, h1, map_add, hh']; abel
  · simp only [Prod.snd_sub, h2]; abel

/-- The solution of `½ tr(σσᵀ D²u) + ∫ (b·Du - c u + f) dκ + r = 0` in `O`, `u = g` on `∂O`, for
bounded `r`. For `r = τ KL(κ | μ)` this is the on-policy Bellman equation (18). -/
def V (κ : Kernel X A) [IsMarkovKernel κ] (r : Bb X) : J := M.U κ (Bb.toLp M.p M.ν r)

section V

variable (κ κ' : Kernel X A) [IsMarkovKernel κ] [IsMarkovKernel κ'] (r r' : Bb X)

lemma solves_V : M.Solves (Bb.toLp M.p M.ν (avg κ (M.q (M.V κ r)) + r)) (M.V κ r) := by
  rw [map_add, add_comm]; exact M.solves_U κ _

variable {κ r} in
/-- Uniqueness for the on-policy Bellman equation. -/
lemma eq_V {u : J} (hu : M.Solves (Bb.toLp M.p M.ν (avg κ (M.q u) + r)) u) : u = M.V κ r := by
  have := sub_eq_G κ (e := 0) hu (M.solves_V κ r) (by
    rw [← M.q_sub, map_sub]; abel)
  rw [map_zero, map_zero] at this
  exact sub_eq_zero.1 this

/-- **Performance difference lemma** (Lemma 3.2). -/
theorem V_sub_V : M.V κ r - M.V κ' r' = M.G κ (Bb.toLp M.p M.ν
    (avg κ (M.q (M.V κ' r')) + r - (avg κ' (M.q (M.V κ' r')) + r'))) :=
  sub_eq_G κ (M.solves_V κ r) (M.solves_V κ' r') (by rw [← M.q_sub, map_sub]; abel)

lemma ev_V_sub_V (x : X) : M.ev (M.V κ r) x - M.ev (M.V κ' r') x
    = M.E κ (avg κ (M.q (M.V κ' r')) + r - (avg κ' (M.q (M.V κ' r')) + r')) x := by
  rw [E_apply, ← V_sub_V, map_sub, Bb.sub_apply]

lemma V_sub_V_same : M.V κ r - M.V κ r' = M.G κ (Bb.toLp M.p M.ν (r - r')) := by
  rw [V_sub_V, add_sub_add_left_eq_sub]

lemma ev_V_eq_add (x : X) : M.ev (M.V κ r) x = M.ev (M.V κ 0) x + M.E κ r x := by
  have := M.ev_V_sub_V κ κ r 0 x
  rw [add_zero, add_sub_cancel_left] at this
  linarith

/-- A bound for the value function without the entropy cost. -/
def V₀ : ℝ := ‖M.g.2‖ + M.K * ‖M.q M.g.2‖ + M.C * ‖M.g.1‖

lemma V₀_nonneg : 0 ≤ M.V₀ := by
  have := M.K_nonneg; have := M.C_nonneg; unfold V₀; positivity

lemma norm_V_le : ‖M.V κ r‖ ≤ M.V₀ + M.K * ‖r‖ := by
  have h1 : M.V κ r = M.g.2 + (M.G κ (Bb.toLp M.p M.ν (avg κ (M.q M.g.2) + r)) - M.G κ M.g.1) := by
    rw [← map_sub, map_add, add_comm (Bb.toLp M.p M.ν _)]; rfl
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have h2 := M.norm_G_toLp_le κ (avg κ (M.q M.g.2) + r)
  have h3 := M.norm_G_apply_le κ M.g.1
  have h4 : ‖avg κ (M.q M.g.2) + r‖ ≤ ‖M.q M.g.2‖ + ‖r‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_avg_apply_le _ _) _)
  have h5 := mul_le_mul_of_nonneg_left h4 M.K_nonneg
  have h6 := norm_sub_le (M.G κ (Bb.toLp M.p M.ν (avg κ (M.q M.g.2) + r))) (M.G κ M.g.1)
  unfold V₀
  linarith

end V

end ExitModel

end EntropyAnnealing
