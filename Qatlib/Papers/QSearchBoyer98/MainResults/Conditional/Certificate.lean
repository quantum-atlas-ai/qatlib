/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Budget
public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Reference
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Backward certification at the geometric window sizes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


open Real (sin cos)
open Optimal

private theorem window13 : Budget 10.6993205379072 17.548981 0 0 :=
  end_budget (by norm_num) (by norm_num)

private theorem window12 : Budget 8.916100448256 14.353166 4.545455 1.703638 := by
  refine budget_step (c := 0.51305) (b := 0.51305) (e := 0.097079)
    (g := 0) (j := 1) (h := 0.52804)
    (D := 17.548981) (E := 0) (F := 0) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply plus 7 0.592507 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(8.916100448256:ℝ) = 10.6993205379072 by norm_num]
    exact window13

private theorem window11 : Budget 7.43008370688 11.292282 5.887215 2.509593 := by
  refine budget_step (c := 0.476148) (b := 0.5) (e := 0.111505)
    (g := 0.023852) (j := 1) (h := 0.533648)
    (D := 14.353166) (E := 4.545455) (F := 1.703638) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply minus 6 1.017355 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(7.43008370688:ℝ) = 8.916100448256 by norm_num]
    exact window12

private theorem window10 : Budget 6.1917364224 9.646088 6.016493 2.730996 := by
  refine budget_step (c := 0.52523) (b := 0.52523) (e := 0.121753)
    (g := 0) (j := 1) (h := 0.540377)
    (D := 11.292282) (E := 5.887215) (F := 2.509593) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply plus 5 0.847796 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(6.1917364224:ℝ) = 7.43008370688 by norm_num]
    exact window11

private theorem window9 : Budget 5.159780352 7.848091 5.542912 2.841781 := by
  refine budget_step (c := 0.492658) (b := 0.5) (e := 0.139327)
    (g := 0.007342) (j := 1) (h := 0.548452)
    (D := 9.646088) (E := 6.016493) (F := 2.730996) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply minus 4 0.182898 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(5.159780352:ℝ) = 6.1917364224 by norm_num]
    exact window10

private theorem window8 : Budget 4.29981696 6.207325 4.867875 2.889485 := by
  refine budget_step (c := 0.462206) (b := 0.5) (e := 0.166074)
    (g := 0.037794) (j := 1) (h := 0.558143)
    (D := 7.848091) (E := 5.542912) (F := 2.841781) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply minus 3 0.894783 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(4.29981696:ℝ) = 5.159780352 by norm_num]
    exact window9

private theorem window7 : Budget 3.5831808 5.518717 4.350793 2.767022 := by
  refine budget_step (c := 0.542715) (b := 0.542715) (e := 0.180541)
    (g := 0) (j := 1) (h := 0.569771)
    (D := 6.207325) (E := 4.867875) (F := 2.889485) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply plus 3 0.825144 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(3.5831808:ℝ) = 4.29981696 by norm_num]
    exact window8

private theorem window6 : Budget 2.985984 4.848502 4.103586 2.765557 := by
  refine budget_step (c := 0.553917) (b := 0.553917) (e := 0.20845)
    (g := 0) (j := 1) (h := 0.583725)
    (D := 5.518717) (E := 4.350793) (F := 2.767022) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply plus 2 0.883176 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(2.985984:ℝ) = 3.5831808 by norm_num]
    exact window7

private theorem window5 : Budget 2.48832 3.792947 3.644172 2.88363 := by
  refine budget_step (c := 0.474364) (b := 0.5) (e := 0.252242)
    (g := 0.025636) (j := 1) (h := 0.60047)
    (D := 4.848502) (E := 4.103586) (F := 2.765557) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply minus 2 0.311217 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(2.48832:ℝ) = 2.985984 by norm_num]
    exact window6

private theorem window4 : Budget 2.0736 2.772794 3.121116 3.036963 := by
  refine budget_step (c := 0.40302) (b := 0.5) (e := 0.328896)
    (g := 0.09698) (j := 1) (h := 0.620564)
    (D := 3.792947) (E := 3.644172) (F := 2.88363) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply minus 2 1.306545 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(2.0736:ℝ) = 2.48832 by norm_num]
    exact window5

private theorem window3 : Budget 1.728 2.140894 2.534506 3.037226 := by
  refine budget_step (c := 0.398188) (b := 0.5) (e := 0.389271)
    (g := 0.101812) (j := 1) (h := 0.644676)
    (D := 2.772794) (E := 3.121116) (F := 3.036963) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply minus 1 1.005607 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(1.728:ℝ) = 2.0736 by norm_num]
    exact window4

private theorem window2 : Budget 1.44 1.838668 1.790049 1.791663 := by
  refine budget_step (c := 0.455262) (b := 0.5) (e := 0.031069)
    (g := 0.044738) (j := 0) (h := 0.568001)
    (D := 2.140894) (E := 2.534506) (F := 3.037226) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply minus 1 0.314407 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(1.44:ℝ) = 1.728 by norm_num]
    exact window3

private theorem window1 : Budget 1.2 1.721896 1.572382 1.171544 := by
  refine budget_step (c := 0.544903) (b := 0.544903) (e := 0.000001)
    (g := 0) (j := 0) (h := 0.653885)
    (D := 1.838668) (E := 1.790049) (F := 1.791663) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply plus 1 0.261593 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(1.2:ℝ) = 1.44 by norm_num]
    exact window2

/-- All thirteen backward estimates are uniform over the crossing interval. -/
theorem reference_budget : Budget 1 1.703264 1.782552 0.878661 := by
  refine budget_step (c := 0.640726) (b := 0.640726) (e := 0.000001)
    (g := 0) (j := 0) (h := 0.750001)
    (D := 1.721896) (E := 1.572382) (F := 1.171544) ?_ ?_ ?_ ?_ ?_
  · norm_num [Fit,Flag]
  · apply plus 1 0.741593 (by norm_num) (by norm_num)
    · rw [Close,abs_le]
      norm_num
      constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
    · norm_num [partialSum,term,Finset.sum_range_succ]
  · norm_num [CapBudget]
  · norm_num [Transition]
  · rw [show 6/5*(1:ℝ) = 1.2 by norm_num]
    exact window1

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
