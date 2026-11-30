/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonlinBool08.MainResults.NoDualFourierSamples

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.NonlinBool08.MainResults.BentCore
open Qatlib.Papers.NonlinBool08.MainResults.HiddenShift
open Qatlib.Papers.NonlinBool08.MainResults

/-! A strict consumer checks the impossible control bit at zero shift. -/

example {n : ℕ} {f g : BVec n → ZMod 2}
    (h : HidesShift f g (0 : BVec n)) (w : BVec n) :
    BornProb (a2Sample f g 0) (w, true) = 0 := by
  rw [a2_sample_born h]
  simp [a2Bit]

example : a2BatchQueries 3 6 = 12 := rfl

#check a2_shift_unique_on_good_batch
#check no_dual_sample_batch
