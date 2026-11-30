/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShallowLind26.ShallowSim.ControlledError
import Qatlib.Concepts.FrameEncoding.SharedAncilla.SharedAncillaDefs
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.FrameEncoding.SharedAncilla (l2_opNorm_one)
open Qatlib.Papers.ShallowLind26.ShallowSim

namespace QatlibTests.ShallowLind26ControlledError

/-- Controlling two distinct scalar unitaries preserves the original error budget. -/
theorem scalar_phase_control_error :
    let U : Matrix (Fin 1) (Fin 1) ℂ := 1
    let V : Matrix (Fin 1) (Fin 1) ℂ := -1
    ‖(controlledBlock U - controlledBlock V) *
        blockDiagonal (fun _ : Bool => U * U)‖ ≤ 2 := by
  dsimp only
  apply controlled_error_le _ _ _ _ (by norm_num)
  rw [Matrix.mul_one, Matrix.mul_one, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    l2_opNorm_one]
  norm_num

end QatlibTests.ShallowLind26ControlledError
