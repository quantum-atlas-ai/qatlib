/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.AdiabNoSign20.MainResults.SparseRowSimulation

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.AdiabNoSign20.MainResults.RelatedQueries
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs (run)

/-- First guess the unrelated address 1, then query the initial address 0. -/
private def guessFirst : Tree (Fin 2) Unit Bool Bool :=
  .ask (1,()) fun _ => .ask (0,()) fun _ => .leaf true

/-- A true answer discovers the previously guessed address. -/
private def responseNeighbors (a : Bool) : Finset (Fin 2) := if a then {1} else ∅

example : run (fun _ => true) (restrictTree responseNeighbors false false guessFirst {0} ∅) =
    (false,1) := by decide

example : run (fun _ => false) (restrictTree responseNeighbors false false guessFirst {0} ∅) =
    (true,1) := by decide

example : run (fun _ => false) guessFirst = (true,2) := rfl
