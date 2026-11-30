/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.AdiabaticFlow.SpectralGapSchedule
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace QatlibTests.SpectralGapSchedule

open Qatlib.Concepts.AdiabaticFlow.SpectralGapSchedule

example : interpolate (1 : ℝ) 5 (1 / 2) = 3 := by
  norm_num [interpolate, smul_eq_mul]

example : clockDensity 1 (fun _ => 2) 0 = 1 / 4 := by
  norm_num [clockDensity, inv_pow]

example : HasDerivAt (timeAt 1 (fun _ => 2) 0) (1 / 4) 1 := by
  have h := hasDerivAt_timeAt 1 0 1 (gap := fun _ => 2) continuous_const (by intro; norm_num)
  norm_num [clockDensity, inv_pow] at h
  exact h

private noncomputable def grid (n : ℕ) : ℝ := n / 2

example : leftClock (clockDensity 1 (fun _ => 2)) grid 2 = 1 / 4 := by
  norm_num [leftClock, Finset.sum_range_succ, grid, clockDensity, inv_pow]

example :
    timeAt 1 (fun _ => 2) (grid 0) (grid 2) = leftClock (clockDensity 1 (fun _ => 2)) grid 2 := by
  have monotoneGrid : Monotone grid := by
    intro i j hij
    have hreal : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right hreal (by norm_num)
  have width (j : ℕ) : grid (j + 1) - grid j ≤ 1 / 2 := by
    norm_num [grid, Nat.cast_succ]
    linarith
  have error := timeAt_leftClock_error (rate := 1) (floor := 2) (L := 0)
    (maxWidth := 1 / 2) (gap := fun _ => 2) (by norm_num) (by norm_num) (by norm_num)
    continuous_const (fun _ => le_rfl) (by intro x y; simp)
    grid monotoneGrid 2 (fun j _ => width j)
  simpa only [mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] using error

end QatlibTests.SpectralGapSchedule
