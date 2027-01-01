/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Components
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification of the certified vectors with the four-query recurrence
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Four

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

/-- The first polynomial differs from the symmetric component by the
unique skew term forced by the initial Hermite polynomial. -/
theorem initial : divide 605 denominator first = joined evenCoeffs := by
  apply Certificate.integer_match (by decide) (by decide +kernel)
  intro i hi
  rw [first,ite_eq_right hi,denominator]
  push_cast
  ring

/-- The middle stage has both free components simultaneously. -/
theorem middle : divide 605 denominator second = evenCoeffs+oddCoeffs := by
  ext i
  simp only [divide,evenCoeffs,oddCoeffs,second,Int.cast_add,Pi.add_apply,add_div]

/-- The third stage has the terminal symmetric part and retains the skew component. -/
theorem final : divide 605 denominator third = last 605+oddCoeffs := by
  rw [← Certificate.divide_center 605 (d := denominator) (by decide)]
  ext i
  simp only [divide,oddCoeffs,third,Int.cast_add,Pi.add_apply,add_div]

end Qatlib.Papers.OrderedSearch06.MainResults.Four
