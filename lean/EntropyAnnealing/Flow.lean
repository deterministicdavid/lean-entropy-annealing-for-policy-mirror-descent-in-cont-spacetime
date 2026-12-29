module

public import EntropyAnnealing.Model
public import EntropyAnnealing.GlobalODE

/-!
# The mirror descent flow

* `ExitModel.Vπ τ Z`: the value function `v^{𝛑(Z)}_τ` of the Gibbs policy `𝛑(Z)`.
* `ExitModel.field`: the right-hand side `-(\bar L v^{𝛑(Z)}_{τ_s} + f + τ_s Z)` of the flow.
* `ExitModel.norm_Vπ_sub_le`: `Z ↦ v^{𝛑(Z)}_τ` is Lipschitz on bounded sets (Proposition 3.5).
* `ExitModel.existsUnique_flow`: well-posedness of the flow (Theorem 2.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EntropyAnnealing

namespace ExitModel

variable {X A J : Type*} [MeasurableSpace X] [MeasurableSpace A] [NormedAddCommGroup J]
  [NormedSpace ℝ J] (M : ExitModel X A J)

/-- The value function `v^{𝛑(Z)}_τ`, as an element of `C¹(Ō)`. -/
def Vπ (τ : ℝ) (Z : Bb (X × A)) : J := M.V (gibbs M.μ Z) (τ • kl M.μ Z)

lemma norm_Vπ_le (τ : ℝ) (Z : Bb (X × A)) :
    ‖M.Vπ τ Z‖ ≤ M.V₀ + 2 * M.K * |τ| * ‖Z‖ := by
  refine (M.norm_V_le _ _).trans ?_
  have h1 : ‖τ • kl M.μ Z‖ ≤ |τ| * (2 * ‖Z‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_kl_le _ _) (abs_nonneg _)
  have := mul_le_mul_of_nonneg_left h1 M.K_nonneg
  linarith

lemma norm_q_le (u : J) : ‖M.q u‖ ≤ ‖M.ℓ‖ * ‖u‖ + ‖M.f‖ :=
  (norm_add_le _ _).trans (add_le_add_left (M.ℓ.le_opNorm u) _)

/-- The value function depends on `Z` in a locally Lipschitz way. -/
lemma norm_Vπ_sub_le (τ : ℝ) (Z Z' : Bb (X × A)) :
    ‖M.Vπ τ Z - M.Vπ τ Z'‖
      ≤ M.K * (20 * (‖M.q (M.Vπ τ Z')‖ + |τ| * ‖Z‖) + 2 * |τ|) * ‖Z - Z'‖ := by
  set q' := M.q (M.Vπ τ Z')
  have h0 : avg (gibbs M.μ Z) q' + τ • kl M.μ Z - (avg (gibbs M.μ Z') q' + τ • kl M.μ Z')
      = (avg (gibbs M.μ Z) - avg (gibbs M.μ Z')) (q' + τ • Z)
        + τ • avg (gibbs M.μ Z') (Z - Z') - τ • (lme M.μ Z - lme M.μ Z') := by
    have hs : ∀ w, (avg (gibbs M.μ Z) - avg (gibbs M.μ Z')) w
        = avg (gibbs M.μ Z) w - avg (gibbs M.μ Z') w := fun _ ↦ rfl
    simp only [kl, hs, map_add, map_smul, map_sub, smul_sub]; abel
  have h1 : ‖(avg (gibbs M.μ Z) - avg (gibbs M.μ Z')) (q' + τ • Z)‖
      ≤ 20 * ‖Z - Z'‖ * (‖q'‖ + |τ| * ‖Z‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul (norm_avg_gibbs_sub_le _ _ _) ?_ (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖τ • avg (gibbs M.μ Z') (Z - Z')‖ ≤ |τ| * ‖Z - Z'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_avg_apply_le _ _) (abs_nonneg _)
  have h3 : ‖τ • (lme M.μ Z - lme M.μ Z')‖ ≤ |τ| * ‖Z - Z'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_lme_sub_le _ _ _) (abs_nonneg _)
  rw [Vπ, Vπ, V_sub_V]
  refine (M.norm_G_toLp_le _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ M.K_nonneg
  change ‖avg (gibbs M.μ Z) q' + τ • kl M.μ Z - (avg (gibbs M.μ Z') q' + τ • kl M.μ Z')‖ ≤ _
  rw [h0]
  have := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  linarith

/-- The value function is Lipschitz in the temperature. -/
lemma norm_Vπ_sub_le' (τ τ' : ℝ) (Z : Bb (X × A)) :
    ‖M.Vπ τ Z - M.Vπ τ' Z‖ ≤ M.K * ‖kl M.μ Z‖ * |τ - τ'| := by
  rw [Vπ, Vπ, V_sub_V_same, ← sub_smul]
  refine (M.norm_G_toLp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  linarith

/-- The right-hand side of the mirror descent flow (6). -/
def field (τ : ℝ → ℝ) (s : ℝ) (Z : Bb (X × A)) : Bb (X × A) := -(M.q (M.Vπ (τ s) Z) + τ s • Z)

/-- `Z` solves the mirror descent flow with scheduler `τ` on `[0, ∞)`. -/
def IsFlow (τ : ℝ → ℝ) (Z : ℝ → Bb (X × A)) : Prop := IsSolution (M.field τ) Z

variable {τ : ℝ → ℝ}

lemma lipschitzOnWith_field (hτ : ContinuousOn τ (Ici 0)) (T L : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (M.field τ t) (closedBall 0 L) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hτ.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
  set B' := max B 0
  set L' := max L 0
  have hK := M.K_nonneg
  set Q := ‖M.ℓ‖ * (M.V₀ + 2 * M.K * B' * L') + ‖M.f‖
  have hV := M.V₀_nonneg
  have hc : 0 ≤ ‖M.ℓ‖ * (M.K * (20 * (Q + B' * L') + 2 * B')) + B' := by positivity
  refine ⟨Real.toNNReal (‖M.ℓ‖ * (M.K * (20 * (Q + B' * L') + 2 * B')) + B'), fun t ht ↦ ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun Z hZ Z' hZ' ↦ ?_
  have hτB : |τ t| ≤ B' := (hB t ht).trans (le_max_left _ _)
  have hZL : ‖Z‖ ≤ L' := (mem_closedBall_zero_iff.1 hZ).trans (le_max_left _ _)
  have hZL' : ‖Z'‖ ≤ L' := (mem_closedBall_zero_iff.1 hZ').trans (le_max_left _ _)
  have hQ : ‖M.q (M.Vπ (τ t) Z')‖ ≤ Q := by
    refine (M.norm_q_le _).trans ?_
    have := M.norm_Vπ_le (τ t) Z'
    have : ‖M.Vπ (τ t) Z'‖ ≤ M.V₀ + 2 * M.K * B' * L' := this.trans (by gcongr)
    exact add_le_add_left (mul_le_mul_of_nonneg_left this (norm_nonneg _)) _
  rw [dist_eq_norm, dist_eq_norm]
  have h0 : M.field τ t Z - M.field τ t Z'
      = -(M.q (M.Vπ (τ t) Z) - M.q (M.Vπ (τ t) Z')) - τ t • (Z - Z') := by
    simp only [field, smul_sub]; abel
  rw [h0]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs, Real.coe_toNNReal _ hc, add_mul]
  refine add_le_add ((M.norm_q_sub_le _ _).trans ?_) (by gcongr)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((M.norm_Vπ_sub_le _ _ _).trans ?_) (norm_nonneg _)
  gcongr

lemma continuousOn_field (hτ : ContinuousOn τ (Ici 0)) (Z : Bb (X × A)) :
    ContinuousOn (M.field τ · Z) (Ici 0) := by
  have h1 : ContinuousOn (fun s ↦ M.Vπ (τ s) Z) (Ici 0) := by
    have : LipschitzWith ⟨M.K * ‖kl M.μ Z‖, mul_nonneg M.K_nonneg (norm_nonneg _)⟩
        (fun t ↦ M.Vπ t Z) := LipschitzWith.of_dist_le_mul fun t t' ↦ by
      rw [dist_eq_norm, Real.dist_eq]; exact M.norm_Vπ_sub_le' t t' Z
    exact this.continuous.comp_continuousOn hτ
  exact (((M.ℓ.continuous.comp_continuousOn h1).add continuousOn_const).add
    (hτ.smul continuousOn_const)).neg

lemma field_growth (hτ : ContinuousOn τ (Ici 0)) (T : ℝ) :
    ∃ B : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ Z, ‖M.field τ t Z‖ ≤ B * (1 + ‖Z‖) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hτ.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
  set B' := max B 0
  have hK := M.K_nonneg
  have hV := M.V₀_nonneg
  have hc : 0 ≤ (‖M.ℓ‖ * M.V₀ + ‖M.f‖) + (‖M.ℓ‖ * (2 * M.K * B') + B') := by positivity
  refine ⟨Real.toNNReal ((‖M.ℓ‖ * M.V₀ + ‖M.f‖) + (‖M.ℓ‖ * (2 * M.K * B') + B')),
    fun t ht Z ↦ ?_⟩
  have hτB : |τ t| ≤ B' := (hB t ht).trans (le_max_left _ _)
  rw [field, norm_neg, Real.coe_toNNReal _ hc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖M.q (M.Vπ (τ t) Z)‖ ≤ ‖M.ℓ‖ * (M.V₀ + 2 * M.K * B' * ‖Z‖) + ‖M.f‖ :=
    (M.norm_q_le _).trans (by have := M.norm_Vπ_le (τ t) Z; gcongr; exact this.trans (by gcongr))
  have h2 : |τ t| * ‖Z‖ ≤ B' * ‖Z‖ := by gcongr
  have h3 : 0 ≤ (‖M.ℓ‖ * M.V₀ + ‖M.f‖) * ‖Z‖ := by positivity
  have h4 : 0 ≤ ‖M.ℓ‖ * (2 * M.K * B') + B' := by positivity
  linarith

/-- **Well-posedness of the mirror descent flow** (Theorem 2.3). -/
theorem existsUnique_flow (hτ : ContinuousOn τ (Ici 0)) (Z₀ : Bb (X × A)) :
    (∃ Z : ℝ → Bb (X × A), Z 0 = Z₀ ∧ M.IsFlow τ Z) ∧
      ∀ Z Z' : ℝ → Bb (X × A), Z 0 = Z' 0 → M.IsFlow τ Z → M.IsFlow τ Z' → EqOn Z Z' (Ici 0) :=
  existsUnique_solution (M.continuousOn_field hτ) (M.lipschitzOnWith_field hτ)
    (M.field_growth hτ) Z₀

variable {M} {Z : ℝ → Bb (X × A)}

lemma IsFlow.continuousOn (hZ : M.IsFlow τ Z) : ContinuousOn Z (Ici 0) :=
  fun t ht ↦ (hZ t ht).continuousWithinAt

/-- The derivative of a solution is continuous, that is, `Z` is of class `C¹` on `[0, ∞)`. -/
lemma IsFlow.continuousOn_deriv (hτ : ContinuousOn τ (Ici 0)) (hZ : M.IsFlow τ Z) :
    ContinuousOn (fun s ↦ M.field τ s (Z s)) (Ici 0) := by
  intro t ht
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hZ.continuousOn.mono (Icc_subset_Ici_self : Icc 0 (t + 1) ⊆ Ici 0))
  obtain ⟨K, hK⟩ := M.lipschitzOnWith_field hτ (t + 1) L
  have h1 := continuousOn_prod_of_continuousOn_lipschitzOnWith'
    (fun p : ℝ × Bb (X × A) ↦ M.field τ p.1 p.2) K (s := Icc 0 (t + 1)) (t := closedBall 0 L) hK
    fun y _ ↦ (M.continuousOn_field hτ y).mono Icc_subset_Ici_self
  have h2 : ContinuousOn (fun s ↦ M.field τ s (Z s)) (Icc 0 (t + 1)) :=
    h1.comp (f := fun s ↦ (s, Z s))
      (continuousOn_id.prodMk (hZ.continuousOn.mono Icc_subset_Ici_self))
      fun s hs ↦ ⟨hs, mem_closedBall_zero_iff.2 (hL s hs)⟩
  refine (h2 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

end ExitModel

end EntropyAnnealing
