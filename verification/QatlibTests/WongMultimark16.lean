/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.WongMultimark16.Search.RateError
import Qatlib.Papers.WongMultimark16.Search.TwoClassTransfer

open Qatlib.Papers.WongMultimark16 Qatlib.Foundations.PureStateMath
open scoped Matrix

example : ‖(HamiltonianEvolution (twoClassHamiltonian (1 / 4)) 0 *ᵥ
    twoClassStart (1 / 4)) 0‖ ^ 2 = 1 / 4 := by
  rw [two_class_probability _ _ (by norm_num) (by norm_num)]
  norm_num

example : 0 < 2 / 8 - Qatlib.Papers.WongMultimark16.firstStageRate 8 1 := by
  have h := (first_stage_error_bounds 8 1 (by norm_num) (by norm_num)).1
  norm_num at h ⊢
  linarith
