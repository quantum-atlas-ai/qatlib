/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.StructSearch98.ConflictPhase.OneStep

open Qatlib.Papers.StructSearch98

example : amplitude (fun _ : Fin 1 => true) (fun _ => true) = 1 := by
  simp [amplitude_eq_delta]

example : amplitude (fun _ : Fin 1 => true) (fun _ => false) = 0 := by
  have h : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun heq =>
    Bool.noConfusion (congrFun heq 0)
  rw [amplitude_eq_delta, ite_eq_right h]
