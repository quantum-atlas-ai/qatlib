/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.LogInterval
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Logarithm estimates for q = 7
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

/-- Bounds on the first logarithm for q = 7 from 17 odd powers. -/
theorem firstLog7 {x : ℝ} (hx : Encloses x 2.80532554063847 2.80532554068312) :
    Encloses (log x) 1.03151958950879 1.0315195895367 := by
  apply hx.logarithm (a := 0.47442078775093) (b := 0.47442078775711) 17
  · constructor <;> norm_num
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · norm_num [truncation,Finset.sum_range_succ]
  · norm_num [truncation,Finset.sum_range_succ]

/-- Bounds on the second logarithm for q = 7 from 17 odd powers. -/
theorem secondLog7 {x : ℝ} (hx : Encloses x 3.03824052382389 3.03824052384464) :
    Encloses (log x) 1.11127857280219 1.1112785729177 := by
  apply hx.logarithm (a := 0.50473480016832) (b := 0.50473480017088) 17
  · constructor <;> norm_num
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · norm_num [truncation,Finset.sum_range_succ]
  · norm_num [truncation,Finset.sum_range_succ]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
