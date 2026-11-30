/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QLinSysDense17.MainResults.SignedReciprocal
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QLinSysDense17.MainResults.SignedReciprocal

example : accepted 2 (fun _ : Unit => -1 / 2) (fun _ => 1) () = -1 := by
  norm_num [accepted]
