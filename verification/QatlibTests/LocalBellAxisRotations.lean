/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.LocalBellSh24.AxisRotations

namespace QatlibTests.LocalBellAxisRotations

open Matrix
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Papers.LocalBellSh24.AxisRotations

/-- The standard phase gate setting pairs a left X letter with a right Y
letter. The physical rotation and its adjoint are the exact matrices. -/
public theorem phase_setting_x_to_y :
    rotation (settingGates 2) * P1 .X * (rotation (settingGates 2))ᴴ =
      transportedPhase (settingGates 2) .X • P1 .Y := by
  exact physical_setting_matches 2 0

end QatlibTests.LocalBellAxisRotations
