/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.GraphModelMath.FixedBlocks
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.GraphModelMath.FixedBlocks

private def separated : Assignment (Fin 2) (Fin 2) := fun v c => decide (v = c)

private def shared : Assignment (Fin 2) (Fin 2) := fun _ c => decide (c = 0)

example : penalty (fun _ => 1) ({(0, 1)} : Finset (Fin 2 × Fin 2))
    (fun _ => 1) separated = 0 := by decide

example : penalty (fun _ => 1) ({(0, 1)} : Finset (Fin 2 × Fin 2))
    (fun _ => 1) shared = 3 := by decide

example : Feasible (fun _ => 1) ({(0, 1)} : Finset (Fin 2 × Fin 2))
    (fun _ => 1) separated := (penalty_eq_zero_iff _ _ _ _).mp (by decide)

example : ¬ Feasible (fun _ => 1) ({(0, 1)} : Finset (Fin 2 × Fin 2))
    (fun _ => 1) shared := fun h => by
  have hz := (penalty_eq_zero_iff _ _ _ _).mpr h
  exact (by decide : penalty (fun _ => 1) ({(0, 1)} : Finset (Fin 2 × Fin 2))
    (fun _ => 1) shared ≠ 0) hz
