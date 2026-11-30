/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HiddenLearn21.Reductions
import Mathlib.Data.Fintype.Fin

open Qatlib.Foundations.HiddenGraph.SubsetQueries
open Qatlib.Papers.HiddenLearn21.Reductions

private def completePair : SimpleGraph (Fin 2) := ⊤

example : InducedOr completePair {0, 1} := by
  rw [induced_pair_iff]
  change (0 : Fin 2) ≠ 1
  decide

example : cutCount (⊤ : SimpleGraph (Fin 2)) Finset.univ = 0 := by
  simp [cutCount]

private def upperPair (i j : Fin 2) : ZMod 2 := if i = 0 ∧ j = 1 then 1 else 0

private def first (i : Fin 2) : ZMod 2 := if i = 0 then 1 else 0

private def second (i : Fin 2) : ZMod 2 := if i = 1 then 1 else 0

example : inducedParity upperPair first + inducedParity upperPair (first + second) = 1 := by
  decide
