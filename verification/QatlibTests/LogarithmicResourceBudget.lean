/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QPreimage16.BudgetInversion.ProductLog
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.QPreimage16.BudgetInversion

example : logBudget 1 2 = 2 := by
  unfold logBudget
  rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  norm_num

example : scaledBits 1 2 * Real.exp (scaledBits 1 2) =
    (Real.log 2 / 1 / 2) * Real.exp (Real.log 2 / 1 * 2) := by
  apply (budget_eq_iff_product_log (by norm_num) (by norm_num) 2).mp
  unfold logBudget
  rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  norm_num

example : logBudget 0 6 = 3 := (zero_overhead_eq 6 3).mpr (by norm_num)
