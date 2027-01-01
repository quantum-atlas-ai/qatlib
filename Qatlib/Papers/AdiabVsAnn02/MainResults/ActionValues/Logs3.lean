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
# Logarithm estimates for q = 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

/-- Bounds on the first logarithm for q = 3 from 17 odd powers. -/
theorem firstLog3 {x : ℝ} (hx : Encloses x 1.73449542713983 1.73449542715414) :
    Encloses (log x) 0.55071655101013 0.5507165510184 := by
  apply hx.logarithm (a := 0.26860364067534) (b := 0.26860364067917) 17
  · constructor <;> norm_num
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · norm_num [truncation,Finset.sum_range_succ]
  · norm_num [truncation,Finset.sum_range_succ]

/-- Bounds on the second logarithm for q = 3 from 17 odd powers. -/
theorem secondLog3 {x : ℝ} (hx : Encloses x 2.11614081156795 2.11614081157503) :
    Encloses (log x) 0.74959405789156 0.74959405789495 := by
  apply hx.logarithm (a := 0.35818047997848) (b := 0.35818047997995) 17
  · constructor <;> norm_num
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · norm_num [truncation,Finset.sum_range_succ]
  · norm_num [truncation,Finset.sum_range_succ]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
