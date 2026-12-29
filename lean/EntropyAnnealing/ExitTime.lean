module

public import EntropyAnnealing.Setting

/-!
# Exit times of continuous processes

For a process `X` with continuous paths in `ℝᵈ` and an open set `O`:

* `exitTime X O`: the first exit time, with values in `[0, ∞]`.
* `lt_exitTime_iff`: `t < exitTime` if and only if the path stays in `O` on `[0, t]`.
* `measurableSet_lt_exitTime`: the set `{(t, w) | t < exitTime X O w}` is measurable.
* `mem_frontier_exit`: a path which starts in `O` and leaves it is in `∂O` at the exit time.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace Topology
open scoped ENNReal NNReal Topology

noncomputable section

namespace EntropyAnnealing

/-- Lebesgue measure on `[0, ∞)`, denoted `dt`. -/
def dt : Measure ℝ≥0 := volume.comap NNReal.toReal

lemma isClosedEmbedding_toReal : IsClosedEmbedding NNReal.toReal :=
  ⟨NNReal.isEmbedding_coe, by rw [NNReal.range_coe]; exact isClosed_Ici⟩

instance : IsFiniteMeasureOnCompacts dt :=
  IsFiniteMeasureOnCompacts.comap' _ NNReal.continuous_coe isClosedEmbedding_toReal.measurableEmbedding

instance : SigmaFinite dt := inferInstance

lemma dt_lt (a : ℝ≥0∞) : dt {t | (t : ℝ≥0∞) < a} = a := by
  rw [dt, isClosedEmbedding_toReal.measurableEmbedding.comap_apply]
  induction a with
  | top =>
    have : NNReal.toReal '' {t : ℝ≥0 | (t : ℝ≥0∞) < ∞} = Ici 0 := by
      ext x; constructor
      · rintro ⟨t, -, rfl⟩; exact t.2
      · exact fun hx ↦ ⟨⟨x, hx⟩, ENNReal.coe_lt_top, rfl⟩
    rw [this, Real.volume_Ici]
  | coe a =>
    have : NNReal.toReal '' {t : ℝ≥0 | (t : ℝ≥0∞) < a} = Ico 0 (a : ℝ) := by
      ext x; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.2, NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 ht)⟩
      · exact fun hx ↦ ⟨⟨x, hx.1⟩, ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 hx.2), rfl⟩
    rw [this, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]

variable {Ω : Type*} {d : ℕ} {X : ℝ≥0 → Ω → Eu d} {O : Set (Eu d)} {w : Ω}

/-- The first exit time from `O`. -/
def exitTime (X : ℝ≥0 → Ω → Eu d) (O : Set (Eu d)) (w : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : X t w ∉ O), (t : ℝ≥0∞)

/-- If the path leaves `O`, then the infimum is attained. -/
lemma exists_exitTime_eq (hO : IsOpen O) (hX : Continuous fun t ↦ X t w)
    (h : exitTime X O w ≠ ∞) :
    ∃ T : ℝ≥0, exitTime X O w = T ∧ X T w ∉ O ∧ ∀ t < T, X t w ∈ O := by
  set F : Set ℝ≥0 := {t | X t w ∉ O}
  have hne : F.Nonempty := by
    by_contra hF
    refine h ?_
    simp only [exitTime, iInf_eq_top]
    exact fun t ht ↦ absurd ⟨t, ht⟩ hF
  have hcl : IsClosed F := hO.isClosed_compl.preimage hX
  have hT : sInf F ∈ F := hcl.csInf_mem hne (OrderBot.bddBelow F)
  refine ⟨sInf F, le_antisymm (iInf₂_le (sInf F) hT) (le_iInf₂ fun t ht ↦ ?_), hT, fun t ht ↦ ?_⟩
  · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow F) ht)
  · by_contra h'
    exact absurd (csInf_le (OrderBot.bddBelow F) h') (not_le.2 ht)

lemma lt_exitTime_iff (hO : IsOpen O) (hX : Continuous fun t ↦ X t w) (t : ℝ≥0) :
    (t : ℝ≥0∞) < exitTime X O w ↔ ∀ s ≤ t, X s w ∈ O := by
  constructor
  · intro h s hs
    by_contra h'
    exact absurd (iInf₂_le s h' : exitTime X O w ≤ s)
      (not_le.2 ((ENNReal.coe_le_coe.2 hs).trans_lt h))
  · intro h
    by_cases htop : exitTime X O w = ∞
    · rw [htop]; exact ENNReal.coe_lt_top
    · obtain ⟨T, hT, hT', -⟩ := exists_exitTime_eq hO hX htop
      rw [hT, ENNReal.coe_lt_coe]
      by_contra h'
      exact hT' (h T (not_lt.1 h'))

/-- At a finite exit time the path is on the boundary. -/
lemma mem_frontier_exit (hO : IsOpen O) (hX : Continuous fun t ↦ X t w) (h0 : X 0 w ∈ O)
    (h : exitTime X O w ≠ ∞) : X (exitTime X O w).toNNReal w ∈ frontier O := by
  obtain ⟨T, hT, hT', hlt⟩ := exists_exitTime_eq hO hX h
  rw [hT, ENNReal.toNNReal_coe, hO.frontier_eq]
  refine ⟨?_, hT'⟩
  have hT0 : 0 < T := pos_iff_ne_zero.2 fun h' ↦ hT' (h' ▸ h0)
  have hne : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  exact mem_closure_of_tendsto (hX.tendsto T |>.mono_left (nhdsWithin_le_nhds (s := Iio T)))
    (eventually_mem_nhdsWithin.mono fun t ht ↦ hlt t ht)

/-- The set of times before the exit time, jointly in the time and the path. With
`F = Oᶜ` it is `{inf_{r ∈ [0,1]} dist (X_{r t}, F) > 0}`, and the infimum can be taken over a
countable dense set. -/
lemma measurableSet_lt_exitTime [MeasurableSpace Ω] (hO : IsOpen O)
    (hX : ∀ w, Continuous fun t ↦ X t w) (hm : ∀ t, Measurable (X t)) :
    MeasurableSet {y : ℝ≥0 × Ω | (y.1 : ℝ≥0∞) < exitTime X O y.2} := by
  have hne : Nonempty (Icc (0 : ℝ≥0) 1) := ⟨⟨0, by simp⟩⟩
  let r : ℕ → Icc (0 : ℝ≥0) 1 := denseSeq _
  let m : ℝ≥0 × Ω → ℝ≥0∞ := fun y ↦ ⨅ n, Metric.infEDist (X (r n * y.1) y.2) Oᶜ
  have hXm : Measurable (Function.uncurry X) := measurable_uncurry_of_continuous_of_measurable hX hm
  have hmm : Measurable m := Measurable.iInf fun n ↦ Metric.continuous_infEDist.measurable.comp
    (hXm.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  have hset : {y : ℝ≥0 × Ω | (y.1 : ℝ≥0∞) < exitTime X O y.2} = {y | 0 < m y} := by
    ext ⟨t, w⟩
    simp only [mem_ofPred_eq, lt_exitTime_iff hO (hX w)]
    have hcont : Continuous fun ρ : Icc (0 : ℝ≥0) 1 ↦ Metric.infEDist (X (ρ * t) w) Oᶜ :=
      Metric.continuous_infEDist.comp ((hX w).comp (by fun_prop))
    have hzero : ∀ y, y ∈ O ↔ 0 < Metric.infEDist y Oᶜ := fun y ↦ by
      rw [pos_iff_ne_zero, Ne, ← Metric.mem_iff_infEDist_zero_of_closed hO.isClosed_compl,
        mem_compl_iff, not_not]
    constructor
    · intro h
      obtain ⟨ρ, -, hρ⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
      refine lt_of_lt_of_le ((hzero _).1 (h (ρ * t) (mul_le_of_le_one_left' ρ.2.2))) ?_
      exact le_iInf fun n ↦ hρ (mem_univ (r n))
    · intro h s hs
      have hle : ∀ ρ : Icc (0 : ℝ≥0) 1, m (t, w) ≤ Metric.infEDist (X (ρ * t) w) Oᶜ := fun ρ ↦
        (denseRange_denseSeq _).induction_on
          (p := fun ρ : Icc (0 : ℝ≥0) 1 ↦ m (t, w) ≤ Metric.infEDist (X (ρ * t) w) Oᶜ) ρ
          (isClosed_le continuous_const hcont) fun n ↦ iInf_le _ n
      rcases eq_or_ne t 0 with rfl | ht
      · have := h.trans_le (hle ⟨0, by simp⟩)
        rw [nonpos_iff_eq_zero.1 hs]
        rw [mul_zero] at this
        exact (hzero _).2 this
      · have := h.trans_le (hle ⟨s / t, zero_le, div_le_one_of_le₀ hs (zero_le)⟩)
        simp only [div_mul_cancel₀ s ht] at this
        exact (hzero _).2 this
  rw [hset]
  exact measurableSet_lt measurable_const hmm

end EntropyAnnealing
