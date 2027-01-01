/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Precision

@[expose] public section

/-!
# The first high-frequency pilot is a proof witness, independent of the implemented schedule
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

/-- Square-root cost scale, used only in the analysis. -/
def scale (N t : ℕ) : ℝ := sqrt ((N : ℝ) / t)

/-- Positive weights at most half the database have positive query scale. -/
theorem scale_positive (hp : 0 < t) (ht : 2 * t ≤ N) : 0 < scale N t := by
  have hn : 0 < N := by omega
  unfold scale
  positivity

private theorem scale_upper (hp : 0 < t) (ht : 2 * t ≤ N) : scale N t ≤ N := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast hp
  apply Real.sqrt_le_iff.mpr
  exact ⟨Nat.cast_nonneg _, le_trans (div_le_self (Nat.cast_nonneg _) ht') (by nlinarith)⟩

/-- By the last stage of a fixed logarithmic prefix, the pilot's frequency exceeds two. -/
theorem prefix_high (hp : 0 < t) (ht : 2 * t ≤ N) :
    2 ≤ (grid (Nat.log 2 N + 2) : ℝ) * phase N t := by
  have hg : 8 * (N : ℝ) ≤ grid (Nat.log 2 N + 2) := by
    have h : 8 * N ≤ grid (Nat.log 2 N + 2) := by
      rw [grid, show Nat.log 2 N + 2 + 2 = (Nat.log 2 N).succ + 3 by omega, pow_add, mul_comm]
      exact Nat.mul_le_mul_right 8 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    exact_mod_cast h
  have h : 8 * scale N t ≤ grid (Nat.log 2 N + 2) := by linarith [scale_upper hp ht]
  have hl : 1 / 4 ≤ phase N t * scale N t := (phase_scale hp ht).1
  linarith [mul_le_mul_of_nonneg_right h (phase_pos hp ht).le]

/-- The first pilot above frequency two lies within the prefix, has precision at most
`16√(N/t)`, and every subsequent stage is in the late regime. -/
theorem transition (hp : 0 < t) (ht : 2 * t ≤ N) :
    ∃ j, j ≤ Nat.log 2 N + 2 ∧ (grid j : ℝ) ≤ 16 * scale N t ∧
      ∀ i, j ≤ i → 2 ≤ (grid i : ℝ) * phase N t := by
  have he : ∃ i : ℕ, 2 ≤ (grid i : ℝ) * phase N t :=
    ⟨_, prefix_high hp ht⟩
  let j := Nat.find he
  have hj : 2 ≤ (grid j : ℝ) * phase N t := Nat.find_spec he
  have hφ := phase_pos hp ht
  have hz : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, grid_initial] at hj
    norm_num at hj
    linarith [(phase_range (by omega) ht).2.1]
  have hx : (grid (j-1) : ℝ) * phase N t < 2 :=
    not_le.mp (Nat.find_min he (show j-1 < j by omega))
  have hg : (grid j : ℝ) = 2 * grid (j-1) := by
    exact_mod_cast (by rw [← grid_next, Nat.sub_add_cancel hz] : grid j = 2 * grid (j-1))
  refine ⟨j, Nat.find_min' he (prefix_high hp ht), ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ hφ).mp
    rw [hg]
    have hl : 1 / 4 ≤ phase N t * scale N t := (phase_scale hp ht).1
    linarith
  intro i hi
  exact hj.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (grid_mono.monotone hi)) hφ.le)

/-- At a nonpremature stop, even a single call costs at least the square-root scale. -/
theorem scale_le_grid (hp : 0 < t) (ht : 2 * t ≤ N) {i : ℕ}
    (hi : 147 / 100 ≤ (grid i : ℝ) * phase N t) :
    scale N t ≤ grid i := by
  apply (mul_le_mul_iff_left₀ (phase_pos hp ht)).mp
  have hu : phase N t * scale N t ≤ 1 / 2 := (phase_scale hp ht).2
  linarith

end Qatlib.Papers.QCounting98.MainResults.CountRel
