/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.AmplitudeCore.FixedPointAA.CubicFixedPoint

open Qatlib.Concepts.AmplitudeCore.FixedPointAA

-- The first nontrivial word charges both directions of preparation.
example : countAccess .preparation (cubicAccessWord 1) = 3 ∧
    countAccess .seedPhase (cubicAccessWord 1) = 1 ∧
    countAccess .goodPhase (cubicAccessWord 1) = 1 := by
  decide
