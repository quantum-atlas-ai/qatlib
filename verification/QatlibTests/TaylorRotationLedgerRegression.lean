/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TruncTaylor14.EndToEnd.RotationLedger

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.TruncTaylor14.RotationLedger

example : rotationTCount [0, 1, 0, 2, 1] = 3 := by decide

example : rotationTCount [0, 0, 0] = 0 := by decide

example (xs ys : List (Instruction (Fin 2))) :
    segmentTCount (xs ++ ys) = segmentTCount xs + segmentTCount ys := segment_t_count_append xs ys

open scoped Matrix.Norms.L2Operator in
example (xs : List (Instruction (Fin 2))) :
    ‖compiledProduct xs - (xs.map Instruction.target).prod‖ ≤
      (xs.map Instruction.errorBudget).sum := compiled_product_error xs
