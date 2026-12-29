module

public import EntropyAnnealing.BddFunctions

/-!
# Global solutions of ordinary differential equations in Banach spaces

`existsUnique_solution`: the equation `u' = F(t, u)` on `[0, ∞)` has exactly one solution for each
initial value, if `F` is continuous in time, Lipschitz in space on bounded sets, and of linear
growth, both uniformly on bounded time intervals. This is stated for the space `B_b(X)`, where the
truncation `Bb.clip` is available.

This file adapts the file of the same name in the MIT-licensed project
https://github.com/deterministicdavid/lean-fisher-rao-grad-flow-for-ent-reg-MDPs.
-/

@[expose] public section

open Set Metric
open scoped NNReal Topology

noncomputable section

namespace EntropyAnnealing

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E → E} {u v : ℝ → E}
  {x₀ : E}

/-- `u` solves `u' = F(t, u)` on `[0, ∞)`, with a one-sided derivative at `0`. -/
def IsSolution (F : ℝ → E → E) (u : ℝ → E) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F t (u t)) (Ici 0) t

/-- Uniqueness on `[0, T]`, if `F` is Lipschitz on bounded sets. -/
theorem eqOn_Icc_of_lipschitzOn {T : ℝ}
    (hL : ∀ L : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) (closedBall 0 L))
    (h0 : u 0 = v 0)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F t (u t)) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (F t (v t)) (Icc 0 T) t) :
    EqOn u v (Icc 0 T) := by
  have hcu : ContinuousOn u (Icc 0 T) := fun t ht ↦ (hu t ht).continuousWithinAt
  have hcv : ContinuousOn v (Icc 0 T) := fun t ht ↦ (hv t ht).continuousWithinAt
  obtain ⟨L₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcu
  obtain ⟨L₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcv
  obtain ⟨K, hK⟩ := hL (max L₁ L₂)
  have aux : ∀ {w : ℝ → E}, (∀ t ∈ Icc 0 T, HasDerivWithinAt w (F t (w t)) (Icc 0 T) t) →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt w (F t (w t)) (Ici t) t := fun hw t ht ↦
    (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique_of_mem_Icc_right (v := F)
    (s := fun _ ↦ closedBall 0 (max L₁ L₂)) (fun t ht ↦ hK t (Ico_subset_Icc_self ht)) hcu (aux hu)
    (fun t ht ↦ mem_closedBall_zero_iff.2 ((h₁ t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
    hcv (aux hv)
    (fun t ht ↦ mem_closedBall_zero_iff.2
      ((h₂ t (Ico_subset_Icc_self ht)).trans (le_max_right _ _)))
    h0

/-- Solutions of `u' = F(t, u)` on the intervals `[0, T]` give a solution on `[0, ∞)`, if they are
unique. -/
theorem exists_Ici_of_forall_Icc
    (hex : ∀ T : ℝ≥0, ∃ u : ℝ → E, u 0 = x₀ ∧
      ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt u (F t (u t)) (Icc 0 T) t)
    (huniq : ∀ (T : ℝ) (u v : ℝ → E), u 0 = v 0 →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt u (F t (u t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt v (F t (v t)) (Icc 0 T) t) → EqOn u v (Icc 0 T)) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ IsSolution F u := by
  choose U hU0 hU using fun n : ℕ ↦ hex n
  simp only [NNReal.coe_natCast] at hU
  have heq : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) n → U ⌈t⌉₊ t = U n t := fun n t ht ↦
    huniq t _ _ ((hU0 _).trans (hU0 _).symm)
      (fun r hr ↦ (hU _ r ⟨hr.1, hr.2.trans (Nat.le_ceil t)⟩).mono
        (Icc_subset_Icc_right (Nat.le_ceil t)))
      (fun r hr ↦ (hU n r ⟨hr.1, hr.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)) ⟨ht.1, le_rfl⟩
  refine ⟨fun t ↦ U ⌈t⌉₊ t, by simp [hU0], fun t ht ↦ ?_⟩
  have hlt : t < (⌈t⌉₊ + 1 : ℕ) := (Nat.le_ceil t).trans_lt (by push_cast; linarith)
  have hmem : Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds hlt)
  have htm : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) := ⟨ht, hlt.le⟩
  have h := (hU (⌈t⌉₊ + 1) t htm).mono_of_mem_nhdsWithin hmem
  simp only [heq _ t htm]
  exact h.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun r hr ↦ heq _ r hr) (heq _ t htm)

/-- Existence on `[0, T]` for fields of linear growth which are Lipschitz on bounded sets. The
field is truncated with a retraction `P` onto a ball; as `P` does not increase the norm, the
truncated field has the same linear growth, and Grönwall's inequality keeps the solution in the
region where nothing was changed. -/
theorem exists_solution_Icc [CompleteSpace E] (T : ℝ≥0)
    (hc : ∀ x, ContinuousOn (F · x) (Icc 0 T))
    (hL : ∀ L : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 (T : ℝ), LipschitzOnWith K (F t) (closedBall 0 L))
    {B : ℝ≥0} (hB : ∀ t ∈ Icc 0 (T : ℝ), ∀ x, ‖F t x‖ ≤ B * (1 + ‖x‖))
    (hP : ∀ L : ℝ, 0 ≤ L → ∃ P : E → E, LipschitzWith 1 P ∧ (∀ x, ‖P x‖ ≤ L) ∧
      (∀ x, ‖P x‖ ≤ ‖x‖) ∧ ∀ x, ‖x‖ ≤ L → P x = x) (x₀ : E) :
    ∃ u : ℝ → E, u 0 = x₀ ∧ ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt u (F t (u t)) (Icc 0 T) t := by
  set R := gronwallBound ‖x₀‖ B B T
  have hmono := gronwallBound_mono (norm_nonneg x₀) B.2 B.2
  have hR : 0 ≤ R := (norm_nonneg x₀).trans
    ((gronwallBound_x0 ‖x₀‖ B B).symm.le.trans (hmono T.2))
  obtain ⟨P, hP1, hPL, hPx, hPid⟩ := hP R hR
  obtain ⟨K, hK⟩ := hL R
  have hPm : ∀ x, P x ∈ closedBall (0 : E) R := fun x ↦ mem_closedBall_zero_iff.2 (hPL x)
  set M : ℝ≥0 := B * (1 + ⟨R, hR⟩)
  have hPL' : IsPicardLindelof (fun t x ↦ F t (P x)) (tmin := 0) (tmax := T) ⟨0, by simp⟩ x₀
      (M * T) 0 M K := by
    refine ⟨fun t ht ↦ ?_, fun x _ ↦ hc (P x), fun t ht x _ ↦ ?_, by simp⟩
    · have := (hK t ht).comp (hP1.lipschitzOnWith (s := closedBall x₀ (M * T : ℝ≥0)))
        fun x _ ↦ hPm x
      rwa [mul_one] at this
    · refine (hB t ht _).trans ?_
      have : ‖P x‖ ≤ R := hPL x
      change _ ≤ (B : ℝ) * (1 + R)
      gcongr
  obtain ⟨u, h0, hu⟩ := hPL'.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u, h0, fun t ht ↦ ?_⟩
  have hbd : ∀ t ∈ Icc 0 (T : ℝ), ‖u t‖ ≤ R := fun t ht ↦ by
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (δ := ‖x₀‖) (K := B) (ε := B)
      (a := 0) (b := T) (f' := fun t ↦ F t (P (u t)))
      (fun s hs ↦ (hu s hs).continuousWithinAt)
      (fun s hs ↦ (hu s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
      (by simp [h0]) (fun s hs ↦ (hB s (Ico_subset_Icc_self hs) _).trans (by
        have := hPx (u s)
        nlinarith [B.2, mul_le_mul_of_nonneg_left this B.2])) t ht
    refine h1.trans (hmono ?_)
    simpa using ht.2
  have := hu t ht
  rwa [hPid _ (hbd t ht)] at this

end General

/-! ### The space `B_b(X)` -/

variable {X : Type*} [MeasurableSpace X]

lemma IsBdd.clip {f : X → ℝ} (hf : IsBdd f) (L : ℝ) :
    IsBdd fun x ↦ max (-L) (min L (f x)) :=
  ⟨measurable_const.max (measurable_const.min hf.1), |L|, fun x ↦ by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_abs_self L)).trans (le_max_left _ _),
      max_le (neg_le_abs L) ((min_le_left _ _).trans (le_abs_self L))⟩⟩

/-- Truncation of the values to `[-L, L]`. -/
def Bb.clip (L : ℝ) (f : Bb X) : Bb X := .mk _ (f.isBdd.clip L)

lemma Bb.clip_apply (L : ℝ) (f : Bb X) (x : X) : f.clip L x = max (-L) (min L (f x)) := rfl

lemma Bb.exists_retraction (L : ℝ) (hL : 0 ≤ L) :
    ∃ P : Bb X → Bb X, LipschitzWith 1 P ∧ (∀ x, ‖P x‖ ≤ L) ∧ (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      ∀ x, ‖x‖ ≤ L → P x = x := by
  refine ⟨Bb.clip L, LipschitzWith.of_dist_le_mul fun f g ↦ ?_, fun f ↦ ?_, fun f ↦ ?_,
    fun f hf ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine Bb.norm_le (norm_nonneg _) fun x ↦ ?_
    refine le_trans ?_ ((f - g).abs_apply_le x)
    rw [Bb.sub_apply, Bb.sub_apply, Bb.clip_apply, Bb.clip_apply, max_comm, max_comm (-L)]
    refine (abs_max_sub_max_le_abs _ _ (-L)).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    simp
  · refine Bb.norm_le hL fun x ↦ ?_
    simp only [Bb.clip_apply, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · refine Bb.norm_le (norm_nonneg f) fun x ↦ ?_
    have h := abs_le.1 (f.abs_apply_le x)
    simp only [Bb.clip_apply, abs_le]
    refine ⟨?_, max_le (by linarith [norm_nonneg f]) ((min_le_right _ _).trans h.2)⟩
    exact le_max_of_le_right (le_min (by linarith [norm_nonneg f]) h.1)
  · refine Bb.ext fun x ↦ ?_
    have h := abs_le.1 ((f.abs_apply_le x).trans hf)
    rw [Bb.clip_apply, min_eq_right h.2, max_eq_right h.1]

/-- Global existence and uniqueness for fields of linear growth on `B_b(X)`. Uniqueness is on
`[0, ∞)`, as the values of `u` at negative times are irrelevant. -/
theorem existsUnique_solution {F : ℝ → Bb X → Bb X} (hc : ∀ x, ContinuousOn (F · x) (Ici 0))
    (hL : ∀ T L : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) (closedBall 0 L))
    (hB : ∀ T : ℝ, ∃ B : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ x, ‖F t x‖ ≤ B * (1 + ‖x‖)) (x₀ : Bb X) :
    (∃ u : ℝ → Bb X, u 0 = x₀ ∧ IsSolution F u) ∧
      ∀ u v : ℝ → Bb X, u 0 = v 0 → IsSolution F u → IsSolution F v → EqOn u v (Ici 0) := by
  constructor
  · refine exists_Ici_of_forall_Icc (fun T ↦ ?_) fun T u v h0 hu hv ↦
      eqOn_Icc_of_lipschitzOn (hL T) h0 hu hv
    obtain ⟨B, hB⟩ := hB T
    exact exists_solution_Icc T (fun x ↦ (hc x).mono Icc_subset_Ici_self) (hL T) hB
      Bb.exists_retraction x₀
  · intro u v h0 hu hv t ht
    exact eqOn_Icc_of_lipschitzOn (hL t) h0
      (fun s hs ↦ (hu s hs.1).mono Icc_subset_Ici_self)
      (fun s hs ↦ (hv s hs.1).mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩

end EntropyAnnealing
