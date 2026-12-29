module

public import EntropyAnnealing.HJB

/-!
# The unregularised problem and the regularisation bias

* `hmin q (x) = inf_a q(x, a)`. To have a measurable function in all cases it is defined with a
  dense sequence, see `hmin_apply` for the case of functions which are continuous in `a`.
* `ExitModel.Vopt₀`: the solution of the HJB equation of the unregularised problem.
* `ExitModel.optValue_zero`: it is the optimal value function (Theorem 2.10).
* `ExitModel.norm_Vopt_sub_le`: the bias is bounded by `C ‖H_τ - H‖_{L^p}` (Theorem 2.10).
* `ExitModel.tendsto_Vopt`: `v*_τ → v*_0` in `C¹(Ō)` as `τ → 0` (Theorem 2.10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter TopologicalSpace
open Real (exp log)
open scoped ENNReal NNReal Topology

noncomputable section

namespace EntropyAnnealing

/-! ### Upper bounds for the soft minimum -/

section softmin

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ] {q : A → ℝ}
  {τ : ℝ}

/-- If `q ≤ r` on a set `U`, then the soft minimum is at most `r + τ log (1 / μ(U))`. -/
lemma softmin_le_of_le_on (hτ : 0 < τ) (hq : IsBdd q) {U : Set A} (hU : MeasurableSet U)
    (hμ : 0 < μ.real U) {r : ℝ} (h : ∀ a ∈ U, q a ≤ r) :
    softmin τ μ q ≤ r + τ * log (1 / μ.real U) := by
  have hb : IsBdd fun a ↦ -τ⁻¹ * q a := hq.const_mul _
  obtain ⟨C, hC⟩ := hb.2
  have h1 : exp (-τ⁻¹ * r) * μ.real U ≤ ∫ a, exp (-τ⁻¹ * q a) ∂μ :=
    calc exp (-τ⁻¹ * r) * μ.real U = ∫ _ in U, exp (-τ⁻¹ * r) ∂μ := by simp [mul_comm]
      _ ≤ ∫ a in U, exp (-τ⁻¹ * q a) ∂μ := by
          refine setIntegral_mono_on (integrable_const _).integrableOn
            (integrable_exp_of_bdd hb.1 hC).integrableOn hU fun a ha ↦ Real.exp_le_exp.2 ?_
          rw [neg_mul, neg_mul, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left (h a ha) (inv_pos.2 hτ).le
      _ ≤ _ := setIntegral_le_integral (integrable_exp_of_bdd hb.1 hC)
          (.of_forall fun _ ↦ (Real.exp_pos _).le)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos _).ne' hμ.ne', Real.log_exp] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hτ.le
  have h4 : τ * (-τ⁻¹ * r + log (μ.real U)) = -r + τ * log (μ.real U) := by field_simp
  rw [h4] at h3
  rw [softmin, one_div, Real.log_inv]
  linarith

/-- The value at an atom bounds the soft minimum. For the uniform distribution on `N` points the
error is `τ log N`. -/
lemma softmin_le_atom [MeasurableSingletonClass A] (hτ : 0 < τ) (hq : IsBdd q) {a : A}
    (ha : 0 < μ.real {a}) : softmin τ μ q ≤ q a + τ * log (1 / μ.real {a}) :=
  softmin_le_of_le_on hτ hq (measurableSet_singleton a) ha fun b hb ↦ by
    rw [mem_singleton_iff.1 hb]

lemma le_softmin (hτ : 0 < τ) (hq : IsBdd q) {r : ℝ} (h : ∀ a, r ≤ q a) : r ≤ softmin τ μ q := by
  obtain ⟨C, hC⟩ := hq.2
  have hb : IsBdd fun a ↦ -τ⁻¹ * q a := hq.const_mul _
  obtain ⟨C', hC'⟩ := hb.2
  have := isProbabilityMeasure_tilted (integrable_exp_of_bdd (μ := μ) hb.1 hC')
  rw [← integral_tilted_add_klDiv hτ hq.1 hC]
  have h1 : r ≤ ∫ a, q a ∂(μ.tilted fun a ↦ -τ⁻¹ * q a) := by
    have h2 := integral_mono (μ := μ.tilted fun a ↦ -τ⁻¹ * q a) (integrable_const r)
      (hq.integrable _) h
    rwa [integral_const, probReal_univ, one_smul] at h2
  have : 0 ≤ τ * (klDiv (μ.tilted fun a ↦ -τ⁻¹ * q a) μ).toReal := by positivity
  linarith

end softmin

/-! ### Averages up to `ε` -/

section near

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

lemma exists_avg_near {κ κ' : Kernel X A} [IsMarkovKernel κ] [IsMarkovKernel κ']
    {w : Bb (X × A)} {m : Bb X} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, avg κ w x - ε ≤ m x)
    (h' : ∀ x, m x ≤ avg κ' w x + ε) :
    ∃ (η : Kernel X A) (_ : IsMarkovKernel η), ‖m - avg η w‖ ≤ ε := by
  classical
  set l := avg κ w
  set u := avg κ' w
  -- a policy whose average is the maximum of the two
  obtain ⟨κ'', hκ'', hu⟩ := exists_mix κ κ' (θ := fun x ↦ if l x ≤ u x then 1 else 0)
    (measurable_const.ite (measurableSet_le l.measurable u.measurable) measurable_const)
    (fun x ↦ by split_ifs <;> norm_num) (fun x ↦ by split_ifs <;> norm_num)
  have hu' : ∀ x, avg κ'' w x = max (l x) (u x) := fun x ↦ by
    rw [hu]; split_ifs with hlu
    · rw [max_eq_right hlu]; simp only [sub_self, zero_mul, one_mul, zero_add, u]
    · rw [max_eq_left (not_le.1 hlu).le]; simp only [sub_zero, zero_mul, one_mul, add_zero, l]
  have hb : IsBdd fun x ↦ max (l x) (min (m x) (max (l x) (u x))) := by
    refine ⟨by fun_prop, max ‖l‖ (max ‖m‖ ‖u‖), fun x ↦ ?_⟩
    refine abs_max_le_max_abs_abs.trans (max_le ((l.abs_apply_le x).trans (le_max_left _ _)) ?_)
    refine abs_min_le_max_abs_abs.trans (max_le ((m.abs_apply_le x).trans
      ((le_max_left _ _).trans (le_max_right _ _))) ?_)
    exact abs_max_le_max_abs_abs.trans (max_le ((l.abs_apply_le x).trans (le_max_left _ _))
      ((u.abs_apply_le x).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨η, hη, hη'⟩ := exists_avg_eq (κ := κ) (κ' := κ'') (q := w) (m := .mk _ hb)
    (fun x ↦ le_max_left _ _)
    (fun x ↦ by rw [hu']; exact max_le (le_max_left _ _) (min_le_right _ _))
  refine ⟨η, hη, Bb.norm_le hε fun x ↦ ?_⟩
  rw [hη', Bb.sub_apply, Bb.mk_apply, abs_le]
  have h1 := h x
  have h2 := h' x
  have h3 := le_max_right (l x) (u x)
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
  · rw [sub_le_iff_le_add]
    refine le_trans ?_ (add_le_add_right (le_max_right _ _) ε)
    rcases le_total (m x) (max (l x) (u x)) with h4 | h4
    · rw [min_eq_left h4]; linarith
    · rw [min_eq_right h4]; linarith

end near

/-! ### The minimum over actions -/

section hmin

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [TopologicalSpace A]
  [SeparableSpace A] [Nonempty A]

omit [TopologicalSpace A] [SeparableSpace A] [Nonempty A] in
lemma bddBelow_range_apply (q : Bb (X × A)) (x : X) {ι : Type*} (s : ι → A) :
    BddBelow (range fun i ↦ q (x, s i)) :=
  ⟨-‖q‖, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 (q.abs_apply_le _)).1⟩

/-- `hmin q (x) = inf_a q(x, a)`, the infimum being over a dense sequence of actions. -/
def hmin (q : Bb (X × A)) : Bb X :=
  .mk (fun x ↦ ⨅ n, q (x, denseSeq A n)) ⟨Measurable.iInf fun n ↦
    q.measurable.comp (by fun_prop : Measurable fun x ↦ (x, denseSeq A n)), ‖q‖, fun x ↦ abs_le.2
      ⟨le_ciInf fun _ ↦ (abs_le.1 (q.abs_apply_le _)).1,
        ciInf_le_of_le (bddBelow_range_apply q x _) 0 (q.apply_le _)⟩⟩

lemma hmin_le_denseSeq (q : Bb (X × A)) (x : X) (n : ℕ) : hmin q x ≤ q (x, denseSeq A n) :=
  ciInf_le (bddBelow_range_apply q x _) n

lemma hmin_le {q : Bb (X × A)} {x : X} (hq : Continuous fun a ↦ q (x, a)) (a : A) :
    hmin q x ≤ q (x, a) :=
  (denseRange_denseSeq A).induction_on (p := fun a ↦ hmin q x ≤ q (x, a)) a
    (isClosed_le continuous_const hq) (hmin_le_denseSeq q x)

/-- For functions which are continuous in the action, `hmin` is the infimum over all actions. -/
lemma hmin_apply {q : Bb (X × A)} {x : X} (hq : Continuous fun a ↦ q (x, a)) :
    hmin q x = ⨅ a, q (x, a) :=
  le_antisymm (le_ciInf fun a ↦ hmin_le hq a)
    (le_ciInf fun n ↦ ciInf_le (bddBelow_range_apply q x id) (denseSeq A n))

lemma hmin_le_avg {q : Bb (X × A)} (hq : ∀ x, Continuous fun a ↦ q (x, a)) (κ : Kernel X A)
    [IsMarkovKernel κ] (x : X) : hmin q x ≤ avg κ q x :=
  le_avg_of_le fun a ↦ hmin_le (hq x) a

/-- Measurable selection of almost optimal actions, with values in the dense sequence. -/
lemma exists_selector (q : Bb (X × A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : X → ℕ, Measurable n ∧ ∀ x, q (x, denseSeq A (n x)) < hmin q x + ε := by
  classical
  have h : ∀ x, ∃ n, q (x, denseSeq A n) < hmin q x + ε := fun x ↦
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (hmin q x) hε)
  refine ⟨fun x ↦ Nat.find (h x), measurable_find h fun n ↦ ?_, fun x ↦ Nat.find_spec (h x)⟩
  exact measurableSet_lt (q.measurable.comp (by fun_prop : Measurable fun x ↦ (x, denseSeq A n)))
    ((hmin q).measurable.add_const ε)

/-- Almost optimal policies. -/
lemma exists_near_optimal (q : Bb (X × A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : Kernel X A) (_ : IsMarkovKernel κ), (∀ x, avg κ q x ≤ hmin q x + ε) ∧
      ∀ (q' : Bb (X × A)) x, hmin q' x ≤ avg κ q' x := by
  obtain ⟨n, hn, h⟩ := exists_selector q hε
  have hm : Measurable fun x ↦ denseSeq A (n x) := measurable_from_nat.comp hn
  have h1 : ∀ (q' : Bb (X × A)) x,
      avg (Kernel.deterministic _ hm) q' x = q' (x, denseSeq A (n x)) := fun q' x ↦ by
    rw [avg_apply, Kernel.deterministic_apply,
      integral_dirac' _ _ (q'.isBdd.section_right x).1.stronglyMeasurable]
  exact ⟨Kernel.deterministic _ hm, inferInstance, fun x ↦ by rw [h1]; exact (h x).le,
    fun q' x ↦ by rw [h1]; exact hmin_le_denseSeq q' x _⟩

/-- Differences of minima are averages, up to `ε`. -/
lemma exists_hmin_sub_near (q q' : Bb (X × A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : Kernel X A) (_ : IsMarkovKernel κ), ‖hmin q - hmin q' - avg κ (q - q')‖ ≤ ε := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_near_optimal q hε
  obtain ⟨κ', hκ', h1', h2'⟩ := exists_near_optimal q' hε
  refine exists_avg_near (κ := κ) (κ' := κ') hε.le (fun x ↦ ?_) fun x ↦ ?_
  · simp only [map_sub, Bb.sub_apply]; linarith [h1 x, h2 q' x]
  · simp only [map_sub, Bb.sub_apply]; linarith [h1' x, h2' q x]

lemma hmin_le_smin (μ : Measure A) [IsProbabilityMeasure μ] {q : Bb (X × A)}
    (hq : ∀ x, Continuous fun a ↦ q (x, a)) {τ : ℝ} (hτ : 0 < τ) (x : X) :
    hmin q x ≤ smin μ τ q x :=
  le_softmin hτ (q.isBdd.section_right x) fun a ↦ hmin_le (hq x) a

/-- Pointwise convergence of the soft minimum, if `μ` charges every nonempty open set. -/
lemma tendsto_smin [OpensMeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {q : Bb (X × A)} (hq : ∀ x, Continuous fun a ↦ q (x, a)) (x : X) :
    Tendsto (fun τ ↦ smin μ τ q x) (𝓝[>] 0) (𝓝 (hmin q x)) := by
  rw [tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using hr.trans_le (hmin_le_smin μ hq hτ x)
  · obtain ⟨r', hr', hr'r⟩ := exists_between hr
    obtain ⟨n, hn⟩ : ∃ n, q (x, denseSeq A n) < r' := exists_lt_of_ciInf_lt hr'
    set U : Set A := {a | q (x, a) < r'}
    have hUo : IsOpen U := isOpen_lt (hq x) continuous_const
    have hU : 0 < μ.real U :=
      ENNReal.toReal_pos (hUo.measure_pos μ ⟨_, hn⟩).ne' (measure_ne_top _ _)
    have h1 : Tendsto (fun τ ↦ r' + τ * log (1 / μ.real U)) (𝓝[>] 0) (𝓝 r') := by
      have : Tendsto (fun τ : ℝ ↦ r' + τ * log (1 / μ.real U)) (𝓝 0)
          (𝓝 (r' + 0 * log (1 / μ.real U))) := by
        exact (Continuous.tendsto (by fun_prop) 0)
      rw [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (gt_mem_nhds hr'r), self_mem_nhdsWithin] with τ h2 hτ
    exact (softmin_le_of_le_on hτ (q.isBdd.section_right x) hUo.measurableSet hU
      fun a ha ↦ le_of_lt ha).trans_lt h2

end hmin

/-! ### Bounded pointwise convergence implies convergence in `L^p` -/

lemma tendsto_toLp_zero {X : Type*} [MeasurableSpace X] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp' : p ≠ ∞) (ν : Measure X) [IsFiniteMeasure ν] {l : Filter ℝ} [l.IsCountablyGenerated]
    {r : ℝ → Bb X} {B : ℝ} (hB : ∀ᶠ t in l, ‖r t‖ ≤ B)
    (h : ∀ x, Tendsto (fun t ↦ r t x) l (𝓝 0)) :
    Tendsto (fun t ↦ Bb.toLp p ν (r t)) l (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := (hs.eventually hB).exists_forall_of_atTop
  rw [← tendsto_add_atTop_iff_nat N]
  have h0 : (0 : Lp ℝ p ν) = Bb.toLp p ν 0 := (map_zero _).symm
  rw [h0]
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ ⇑(r (s (n + N))))
    (fun n ↦ (r (s (n + N))).memLp p ν) ⇑(0 : Bb X) ((0 : Bb X).memLp p ν)).2 ?_
  refine tendsto_Lp_finite_of_tendsto_ae hp.out hp'
    (fun n ↦ (r (s (n + N))).measurable.aestronglyMeasurable) ((0 : Bb X).memLp p ν) ?_ ?_
  · refine unifIntegrable_of hp.out hp' (fun n ↦ (r (s (n + N))).measurable.aestronglyMeasurable)
      fun ε _ ↦ ⟨Real.toNNReal B + 1, fun n ↦ ?_⟩
    have : {x | Real.toNNReal B + 1 ≤ ‖r (s (n + N)) x‖₊} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h1 : ((Real.toNNReal B + 1 : ℝ≥0) : ℝ) ≤ ‖r (s (n + N)) x‖ := hx
      have h2 := ((r (s (n + N))).abs_apply_le x).trans (hN _ (Nat.le_add_left N n))
      rw [NNReal.coe_add, NNReal.coe_one] at h1
      have h3 := Real.le_coe_toNNReal B
      rw [Real.norm_eq_abs] at h1
      linarith
    rw [this]; simp
  · exact .of_forall fun x ↦ ((h x).comp hs).comp (tendsto_add_atTop_nat N)

namespace ExitModel

variable {X A J : Type*} [MeasurableSpace X] [MeasurableSpace A] [NormedAddCommGroup J]
  [NormedSpace ℝ J] (M : ExitModel X A J) [TopologicalSpace A] [SeparableSpace A] [Nonempty A]

/-- `b`, `c` and `f` are continuous in the action. -/
structure IsCont : Prop where
  ℓ : ∀ u x, Continuous fun a ↦ M.ℓ u (x, a)
  f : ∀ x, Continuous fun a ↦ M.f (x, a)

variable {M} in
omit [SeparableSpace A] [Nonempty A] in
lemma IsCont.q (h : M.IsCont) (u : J) (x : X) : Continuous fun a ↦ M.q u (x, a) :=
  (h.ℓ u x).add (h.f x)

lemma policyLike_hmin : M.PolicyLike fun u ↦ hmin (M.q u) := fun u u' ε hε ↦ by
  rw [← q_sub]; exact exists_hmin_sub_near _ _ hε

/-- The HJB equation `½ tr(σσᵀ D²v) + H(·, v, Dv) = 0` in `O`, `v = g` on `∂O`, of the
unregularised problem. -/
def IsHJB₀ (v : J) : Prop := M.Solves (Bb.toLp M.p M.ν (hmin (M.q v))) v

variable [CompleteSpace J]

/-- The unregularised HJB equation has exactly one solution (Theorem 2.10). -/
theorem existsUnique_isHJB₀ : ∃! v, M.IsHJB₀ v := by
  simpa only [IsHJB₀, zero_add] using existsUnique_solves M.policyLike_hmin 0

/-- The solution of the unregularised HJB equation. -/
def Vopt₀ : J := M.existsUnique_isHJB₀.choose

lemma isHJB₀_Vopt₀ : M.IsHJB₀ M.Vopt₀ := M.existsUnique_isHJB₀.choose_spec.1

/-- The regularisation bias of the Hamiltonian, `H_τ(·, v*_0, Dv*_0) - H(·, v*_0, Dv*_0)`. -/
def bias (τ : ℝ) : Bb X := smin M.μ τ (M.q M.Vopt₀) - hmin (M.q M.Vopt₀)

variable {M}

lemma bias_nonneg (h : M.IsCont) {τ : ℝ} (hτ : 0 < τ) (x : X) : 0 ≤ M.bias τ x :=
  sub_nonneg.2 (hmin_le_smin M.μ (h.q M.Vopt₀) hτ x)

lemma norm_bias_le {τ : ℝ} (hτ : 0 < τ) : ‖M.bias τ‖ ≤ 2 * ‖M.q M.Vopt₀‖ := by
  rw [two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_smin_le M.μ hτ _) ?_)
  exact Bb.norm_le (norm_nonneg _) fun x ↦ abs_le.2
    ⟨le_ciInf fun _ ↦ (abs_le.1 ((M.q M.Vopt₀).abs_apply_le _)).1,
      ciInf_le_of_le (bddBelow_range_apply _ x _) 0 ((M.q M.Vopt₀).apply_le _)⟩

/-- No policy beats the solution of the unregularised HJB equation. -/
theorem ev_Vopt₀_le (h : M.IsCont) (κ : Kernel X A) [IsMarkovKernel κ] (x : X) :
    M.ev M.Vopt₀ x ≤ M.ev (M.V κ 0) x := by
  have h1 : M.V κ 0 - M.Vopt₀
      = M.G κ (Bb.toLp M.p M.ν (avg κ (M.q M.Vopt₀) - hmin (M.q M.Vopt₀))) :=
    sub_eq_G κ (M.solves_V κ 0) M.isHJB₀_Vopt₀ (by rw [← M.q_sub, map_sub]; abel)
  have h2 := M.E_nonneg κ (r := avg κ (M.q M.Vopt₀) - hmin (M.q M.Vopt₀))
    (fun y ↦ sub_nonneg.2 (hmin_le_avg (h.q _) κ y)) x
  rw [E_apply, ← h1, map_sub, Bb.sub_apply] at h2
  linarith

/-- **The unregularised optimal value function solves the HJB equation** (Theorem 2.10). -/
theorem optValue_zero [MeasurableSpace.CountableOrCountablyGenerated X A] (h : M.IsCont) (x : X) :
    M.optValue 0 x = M.ev M.Vopt₀ x := by
  refine le_antisymm ?_ (le_iInf fun κ ↦ ?_)
  · refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hr
    have hK := M.K'_nonneg
    obtain ⟨κ, hκ, h1, -⟩ := exists_near_optimal (M.q M.Vopt₀)
      (ε := (r - M.ev M.Vopt₀ x) / (M.K' + 1)) (div_pos (sub_pos.2 hr) (by positivity))
    refine iInf_le_of_le ⟨κ, hκ⟩ ?_
    change M.value κ 0 x ≤ _
    rw [value_zero, EReal.coe_le_coe_iff]
    have h2 : M.V κ 0 - M.Vopt₀
        = M.G κ (Bb.toLp M.p M.ν (avg κ (M.q M.Vopt₀) - hmin (M.q M.Vopt₀))) :=
      sub_eq_G κ (M.solves_V κ 0) M.isHJB₀_Vopt₀ (by rw [← M.q_sub, map_sub]; abel)
    have h3 := M.norm_E_le κ (avg κ (M.q M.Vopt₀) - hmin (M.q M.Vopt₀))
    have h4 : ‖avg κ (M.q M.Vopt₀) - hmin (M.q M.Vopt₀)‖
        ≤ (r - M.ev M.Vopt₀ x) / (M.K' + 1) := by
      refine Bb.norm_le (div_nonneg (sub_pos.2 hr).le (by positivity)) fun y ↦ ?_
      rw [Bb.sub_apply, abs_of_nonneg (sub_nonneg.2 (hmin_le_avg (h.q _) κ y))]
      linarith [h1 y]
    have h5 := (M.E κ (avg κ (M.q M.Vopt₀) - hmin (M.q M.Vopt₀))).apply_le x
    rw [E_apply, ← h2, map_sub, Bb.sub_apply, ← map_sub, h2, ← E_apply] at h5
    have h6 : M.K' * ((r - M.ev M.Vopt₀ x) / (M.K' + 1)) ≤ r - M.ev M.Vopt₀ x := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sub_pos.2 hr]
    linarith [mul_le_mul_of_nonneg_left h4 hK]
  · have := κ.2
    change _ ≤ M.value κ.1 0 x
    rw [value_zero, EReal.coe_le_coe_iff]
    exact ev_Vopt₀_le h κ.1 x

/-- **The regularisation bias** (Theorem 2.10), in the norm of `C¹(Ō)`. -/
theorem norm_Vopt_sub_le {τ : ℝ} (hτ : 0 < τ) :
    ‖M.Vopt τ - M.Vopt₀‖ ≤ M.C * ‖Bb.toLp M.p M.ν (M.bias τ)‖ := by
  have h := norm_sub_le_of_policyLike' (N' := fun u ↦ hmin (M.q u)) (M.policyLike_smin hτ)
    (M.isHJB_Vopt hτ) M.isHJB₀_Vopt₀
  have h' : hmin (M.q M.Vopt₀) - smin M.μ τ (M.q M.Vopt₀) = -M.bias τ := by rw [bias, neg_sub]
  simp only [h', map_neg, norm_neg] at h
  exact h

omit [TopologicalSpace A] [SeparableSpace A] [Nonempty A] [CompleteSpace J] in
/-- A policy which is almost optimal for the regularised problem is almost optimal for the
unregularised problem. -/
theorem ev_V_zero_le {τ : ℝ} (hτ : 0 ≤ τ) (Z : Bb (X × A)) (x : X) :
    M.ev (M.V (gibbs M.μ Z) 0) x ≤ M.ev (M.Vπ τ Z) x := by
  rw [Vπ, M.ev_V_eq_add (gibbs M.μ Z) (τ • kl M.μ Z) x]
  have := M.E_nonneg (gibbs M.μ Z) (r := τ • kl M.μ Z)
    (fun y ↦ mul_nonneg hτ (kl_nonneg M.μ Z y)) x
  linarith

/-- `0 ≤ v^{π*_τ}_0 - v*_0 ≤ v*_τ - v*_0` (Theorem 2.10). -/
theorem ev_V_Zopt_le (h : M.IsCont) {τ : ℝ} (hτ : 0 < τ) (x : X) :
    M.ev M.Vopt₀ x ≤ M.ev (M.V (gibbs M.μ (M.Zopt τ)) 0) x ∧
      M.ev (M.V (gibbs M.μ (M.Zopt τ)) 0) x ≤ M.ev (M.Vopt τ) x :=
  ⟨ev_Vopt₀_le h _ x, by rw [← Vπ_Zopt M hτ]; exact ev_V_zero_le hτ.le _ x⟩

/-- The bias of the Hamiltonian vanishes in `L^p` as `τ → 0` (Theorem 2.10). -/
theorem tendsto_bias [OpensMeasurableSpace A] [M.μ.IsOpenPosMeasure] (h : M.IsCont)
    (hp : M.p ≠ ∞) : Tendsto (fun τ ↦ Bb.toLp M.p M.ν (M.bias τ)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_toLp_zero hp M.ν (B := 2 * ‖M.q M.Vopt₀‖) ?_ fun x ↦ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using norm_bias_le hτ
  · have := (tendsto_smin M.μ (h.q M.Vopt₀) x).sub_const (hmin (M.q M.Vopt₀) x)
    rwa [sub_self] at this

/-- `v*_τ → v*_0` in `C¹(Ō)` as `τ → 0` (Theorem 2.10). -/
theorem tendsto_Vopt [OpensMeasurableSpace A] [M.μ.IsOpenPosMeasure] (h : M.IsCont)
    (hp : M.p ≠ ∞) : Tendsto M.Vopt (𝓝[>] 0) (𝓝 M.Vopt₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (tendsto_bias h hp).norm.const_mul M.C
  rw [norm_zero, mul_zero] at h1
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with τ hτ using norm_Vopt_sub_le hτ

end ExitModel

end EntropyAnnealing
