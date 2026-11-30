/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error of a left-endpoint grid

[AnChildsLinYing2024], [fixed preprint](https://arxiv.org/pdf/2411.04010v1),
Lemma 5 Eq. (36), uses a separate Lipschitz estimate in each grid variable.
On one variable the error in a length-`h` cell is at most `L*h²`.
Summing adjacent cells gives the `n*L*h²` quadrature budget.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Qatlib.Papers.LaplaceEigen24

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Error of the constant left sample on a single interval. -/
theorem left_cell_error_le (f : ℝ → E) {L : NNReal} (hf : LipschitzWith L f)
    (a h : ℝ) (hh : 0 ≤ h) :
    ‖(∫ x in a..a + h, f x) - h • f a‖ ≤ (L : ℝ) * h ^ 2 := by
  have hab : a ≤ a + h := le_add_of_nonneg_right hh
  have hdiff : (∫ x in a..a + h, f x - f a) = (∫ x in a..a + h, f x) - h • f a := by
    rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const]
    rw [add_sub_cancel_left]
  rw [← hdiff]
  have hbound : ∀ x ∈ uIoc a (a + h), ‖f x - f a‖ ≤ (L : ℝ) * h := by
    rw [uIoc_of_le hab]
    intro x hx
    rw [← dist_eq_norm]
    apply hf.dist_le_mul_of_le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    linarith [hx.2]
  calc
    ‖(∫ x in a..a + h, f x - f a)‖ ≤ (L : ℝ) * h * |a + h - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (L : ℝ) * h ^ 2 := by rw [add_sub_cancel_left, abs_of_nonneg hh]; ring

/-- A uniform `n`-cell left grid accumulates at most `n` copies of the cell error bound. -/
theorem left_grid_error_le (f : ℝ → E) {L : NNReal} (hf : LipschitzWith L f)
    (a h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    ‖(∫ x in a..a + n * h, f x) - ∑ j ∈ Finset.range n, h • f (a + j * h)‖
      ≤ n * (L : ℝ) * h ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : a + (↑(n + 1) : ℝ) * h = (a + n * h) + h := by
      push_cast
      ring
    have hsum : (∫ x in a..(a + n * h) + h, f x) =
        (∫ x in a..a + n * h, f x) + (∫ x in a + n * h..(a + n * h) + h, f x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.continuous.intervalIntegrable _ _) (hf.continuous.intervalIntegrable _ _)).symm
    rw [hx, hsum, Finset.sum_range_succ]
    rw [show (∫ x in a..a + n * h, f x) + (∫ x in a + n * h..a + n * h + h, f x) -
        ((∑ j ∈ Finset.range n, h • f (a + j * h)) + h • f (a + n * h)) =
        ((∫ x in a..a + n * h, f x) - ∑ j ∈ Finset.range n, h • f (a + j * h)) +
          ((∫ x in a + n * h..a + n * h + h, f x) - h • f (a + n * h)) by abel]
    refine (norm_add_le _ _).trans ((add_le_add ih (left_cell_error_le f hf _ h hh)).trans_eq ?_)
    push_cast
    ring

end Qatlib.Papers.LaplaceEigen24
