/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QGaussProc15.MainResults.FlaggedReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GaussianProcessReadout

open Qatlib.Papers.QGaussProc15.MainResults.FlaggedReadout

private noncomputable def opposite : PreparedBranches 1 where
  uAccept _ := 1
  uReject _ := 0
  vAccept _ := -1
  vReject _ := 0
  norm_u := by norm_num
  norm_v := by norm_num

example :
    (measurementLaw opposite (fun _ => 1) (by intro _; norm_num)).expect observableValue = -1 := by
  rw [expectation_eq_overlap]
  norm_num [opposite]

example : scratchRotation (fun _ : Fin 1 => (7 : ℤ)) (fun e => (e : ℝ)) 0 0 = (0, 7) := by
  rw [scratch_rotation_zero]
  norm_num

end QatlibTests.GaussianProcessReadout
