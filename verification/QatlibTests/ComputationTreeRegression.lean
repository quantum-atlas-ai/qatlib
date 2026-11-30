/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CompTree25.ExpandedWalk

set_option warningAsError true

namespace QatlibTests.ComputationTreeRegression

open Qatlib.Papers.CompTree25.ExpandedWalk
open Qatlib.Concepts.ReversibleTree.Transitions

/-- Padding past the recorded stop index does not change the reversible map. -/
theorem padded_second_slot {W : Type} (step : Nat → W ≃ W) :
    paddedAction step 1 2 = prefixAction step 1 :=
  padded_action_eq_completed step (by decide)

/-- Three doubling blocks have squared costs one, four, and sixteen. -/
theorem first_three_doubling_blocks : doublingSquareCost 2 = 21 := by
  decide

end QatlibTests.ComputationTreeRegression
