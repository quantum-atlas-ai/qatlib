/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.StringQuery.SubstringLce
import Lean.Elab.Tactic.Omega

namespace QatlibTests.SubstringLceRegression

open Qatlib.Concepts.StringQuery.SubstringLce

private def x : List Nat := [2, 1, 2, 1, 2, 0]
private def y : List Nat := [1, 2, 1, 2, 1]

example : slice x 1 3 = [1, 2, 1] := by decide
example : slice x 4 7 = [2, 0] := by decide
example : slice x 7 3 = [] := by decide
example : lce x y 1 0 = 4 := by decide
example : lce x y 2 1 = 3 := by decide
example : lce x y 0 0 = 0 := by decide
example : lce ([] : List Nat) [] 0 0 = 0 := by decide
example : lce x y 0 6 = 0 := by decide

example : x[4]? = x[0]? := by
  have hp : PeriodOn x 0 5 2 := by
    refine ⟨by decide, by decide, ?_⟩
    intro t ht
    have cases_t : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases cases_t with rfl | rfl | rfl <;> decide
  exact period_on_sample (t := 4) hp (by decide)

end QatlibTests.SubstringLceRegression
