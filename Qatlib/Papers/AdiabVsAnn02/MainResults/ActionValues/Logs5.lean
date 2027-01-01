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
# Logarithm estimates for q = 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

/-- Bounds on the first logarithm for q = 5 from 17 odd powers. -/
theorem firstLog5 {x : ℝ} (hx : Encloses x 2.34155339074834 2.34155339077131) :
    Encloses (log x) 0.85081455132398 0.85081455133384 := by
  apply hx.logarithm (a := 0.40147597056586) (b := 0.40147597056998) 17
  · constructor <;> norm_num
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · norm_num [truncation,Finset.sum_range_succ]
  · norm_num [truncation,Finset.sum_range_succ]

/-- Bounds on the second logarithm for q = 5 from 17 odd powers. -/
theorem secondLog5 {x : ℝ} (hx : Encloses x 2.71753281766537 2.71753281767669) :
    Encloses (log x) 0.99972441635795 0.99972441636681 := by
  apply hx.logarithm (a := 0.46200878429473) (b := 0.46200878429638) 17
  · constructor <;> norm_num
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · norm_num [truncation,Finset.sum_range_succ]
  · norm_num [truncation,Finset.sum_range_succ]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
