/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CollisionLB26.EqualitySim.CleanQuery
import Mathlib.Algebra.Field.ZMod

set_option warningAsError true

open Qatlib.Papers.CollisionLB26.EqualitySim
open Qatlib.Concepts.QueryComplexity.EqualityOracle

namespace QatlibTests.CollisionEqualitySimulation

private def input (x : Fin 3) : ZMod 3 := if x = 2 then 2 else 1

example : queryCount cleanWord = 4 := clean_word_query_count

example : runWord input cleanWord (((), (0 : Fin 3), 1, false), 0, 0) =
    (((), 0, 1, true), 0, 0) := by decide

example : runWord input cleanWord (((), (0 : Fin 3), 2, false), 0, 0) =
    (((), 0, 2, false), 0, 0) := by decide

example (c : ℂ) :
    simulate input (EuclideanSpace.single (((), (0 : Fin 3), 1, false), 0, 0) c) =
      EuclideanSpace.single (((), 0, 1, true), 0, 0) c := by
  simpa [input, basisMap] using simulate_single input ((), (0 : Fin 3), 1, false) c

end QatlibTests.CollisionEqualitySimulation
