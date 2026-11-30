/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BettiHardness26.MainResults.PlantedBoundary

set_option warningAsError true

open Qatlib.Papers.BettiHardness26

example : simplexBoundary (Finset.univ : Finset (Fin 3)) {0, 1} = 1 := by decide

example : deletionBoundary (simplexBoundary (Finset.univ : Finset (Fin 3))) {0} = 0 :=
  deletion_boundary_simplexBoundary _ _

example : (fun f => deletionBoundary (fun _ => 0) f) ≠
    simplexBoundary (Finset.univ : Finset (Fin 3)) :=
  (planted_boundary_nonbounding _ ⟨0, Finset.mem_univ _⟩).2.2 _ (fun _ _ => rfl)
