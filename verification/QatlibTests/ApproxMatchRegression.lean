/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ApproxMatch24.Occurrence

set_option warningAsError true

namespace QatlibTests.ApproxMatchRegression

open Qatlib.Concepts.SubstringEq.Universal
open Qatlib.Papers.ApproxMatch24.Occurrence

/-- Two overlapping length-two windows force the endpoints to agree. -/
theorem overlapping_equations :
    let equation : Equation 3 := ⟨0, 1, 2, by decide, by decide⟩
    universalSolution [equation] 0 = universalSolution [equation] 2 := by
  let equation : Equation 3 := ⟨0, 1, 2, by decide, by decide⟩
  have valid := universal_solution_satisfies [equation]
  exact (valid equation (by simp) 0).trans (valid equation (by simp) 1)

/-- Two compact records can overlap, so their union has four positions. -/
theorem overlapping_progressions :
    (reportedPositions [⟨0, 2, 3⟩, ⟨4, 2, 2⟩]).card = 4 := by
  decide

end QatlibTests.ApproxMatchRegression
