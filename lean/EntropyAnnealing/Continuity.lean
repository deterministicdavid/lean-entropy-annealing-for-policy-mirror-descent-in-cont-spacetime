module

public import Mathlib

/-!
# A nonlinear method of continuity

`Γ ⊆ F × E` is the graph of a (possibly multivalued) solution map, `N₀, N₁ : E → F` are
nonlinearities, and we look for solutions `u` of `(h + N₁ u, u) ∈ Γ`. If the problem with `N₀` is
solvable for every `h`, if `N₁ - N₀` is Lipschitz, and if the problems for
`N₀ + t (N₁ - N₀)`, `t ∈ [0, 1]`, satisfy the same a priori estimate
`‖u - u'‖ ≤ C ‖h - h'‖`, then the problem with `N₁` is solvable for every `h`.

This is used for the Hamilton–Jacobi–Bellman equations, in place of the Leray–Schauder theorem.
No compactness is needed.
-/

@[expose] public section

open Set
open scoped NNReal

namespace EntropyAnnealing

variable {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Γ : Set (F × E)} {N₀ D : E → F} {C L : ℝ}

/-- One step of the method of continuity, from `s` to `t` with `|t - s| C L ≤ 1/2`. -/
lemma continuity_step {s t : ℝ} (hC : 0 ≤ C) (hD : ∀ u v, ‖D u - D v‖ ≤ L * ‖u - v‖)
    (hap : ∀ h h' u u', (h + (N₀ u + s • D u), u) ∈ Γ → (h' + (N₀ u' + s • D u'), u') ∈ Γ →
      ‖u - u'‖ ≤ C * ‖h - h'‖)
    (hs : ∀ h, ∃ u, (h + (N₀ u + s • D u), u) ∈ Γ) (hst : |t - s| * (C * L) ≤ 1 / 2) (h : F) :
    ∃ u, (h + (N₀ u + t • D u), u) ∈ Γ := by
  choose S hS using hs
  let T : E → E := fun u ↦ S (h + (t - s) • D u)
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hap _ _ _ _ (hS (h + (t - s) • D u)) (hS (h + (t - s) • D v))
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at h1
    calc ‖T u - T v‖ ≤ C * (|t - s| * (L * ‖u - v‖)) := h1.trans (by have := hD u v; gcongr)
      _ = |t - s| * (C * L) * ‖u - v‖ := by ring
      _ ≤ 1 / 2 * ‖u - v‖ := by gcongr
      _ = _ := by norm_num
  obtain ⟨u, hu, -⟩ := hT.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨u, ?_⟩
  have h2 := hS (h + (t - s) • D u)
  rw [show S (h + (t - s) • D u) = u from hu] at h2
  convert h2 using 2
  rw [sub_smul]; abel

/-- **Nonlinear method of continuity.** -/
theorem exists_of_apriori (hC : 0 ≤ C) (hD : ∀ u v, ‖D u - D v‖ ≤ L * ‖u - v‖)
    (hap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ h h' u u', (h + (N₀ u + t • D u), u) ∈ Γ →
      (h' + (N₀ u' + t • D u'), u') ∈ Γ → ‖u - u'‖ ≤ C * ‖h - h'‖)
    (h0 : ∀ h, ∃ u, (h + N₀ u, u) ∈ Γ) (h : F) : ∃ u, (h + (N₀ u + D u), u) ∈ Γ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (C * L))
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have key : ∀ k : ℕ, k ≤ n + 1 → ∀ h, ∃ u, (h + (N₀ u + ((k : ℝ) / (n + 1)) • D u), u) ∈ Γ := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      refine continuity_step hC hD (hap _ ⟨by positivity, ?_⟩) (ih (by omega)) ?_
      · rw [div_le_one hn0]; exact_mod_cast (by omega : k ≤ n + 1)
      · have : ((k + 1 : ℕ) : ℝ) / (n + 1) - k / (n + 1) = 1 / (n + 1) := by push_cast; ring
        rw [this, abs_of_pos (by positivity), one_div_mul_eq_div, div_le_iff₀ hn0]
        linarith
  have h1 := key (n + 1) le_rfl h
  rw [show ((n + 1 : ℕ) : ℝ) / (n + 1) = 1 by push_cast; exact div_self hn0.ne'] at h1
  simpa only [one_smul] using h1

end EntropyAnnealing
