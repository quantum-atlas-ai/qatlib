/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdversarySrch07.MainResults.OracleSimulation

/-! # Boundary checks for the ordinary and cyclic ordered-search reductions -/

open Qatlib.Papers.AdversarySrch07.MainResults

-- The positive orientation for the middle of a three-position chain yields 011100.
example :
    let x := encodeCircleLabel (1 : Fin 3) true
    [circleBit x 0, circleBit x 1, circleBit x 2,
      circleBit x 3, circleBit x 4, circleBit x 5] =
      [false, true, true, true, false, false] := by decide

-- At width one the two cyclic strings still require different orientation readouts.
example :
    orientationWeight (n := 1) (by decide) 1 true = 0 ∧
      orientationWeight (n := 1) (by decide) 1 false = 1 := by
  have h : circleOrientation (n := 1) (by decide) 1 = false := by decide
  simp [orientation_weight_eq, h]

-- Both cyclic orientations decode to the same position, but only the positive
-- encoding is a valid output when simulating a cyclic solver on an ordinary input.
example :
    ordinaryReadout (n := 3) (by decide) (some (encodeCircleLabel 1 false)) = none ∧
      ordinaryReadout (n := 3) (by decide) (some (encodeCircleLabel 1 true)) = some 1 := by
  decide
