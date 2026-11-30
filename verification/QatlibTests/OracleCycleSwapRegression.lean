/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OracleUseless11.MainResults.CycleSwapTest

/-!
# Swap measurement consumer

The four-cycle and two disjoint transpositions have distinct symmetric outcome weights.
-/

set_option warningAsError true

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.OracleUseless11.MainResults

/-- A four-cycle assembled from three consecutive transpositions. -/
private def cycle : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- The involution consisting of two disjoint transpositions. -/
private def involution : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

example : QueryCount (permutationQueryWord 4) = 1 := rfl

example : reciprocalCount cycle = 0 := by decide

example : reciprocalCount involution = 4 := by decide

example : symmetricSwapProb cycle = 1 / 2 := by
  rw [symmetric_swap_prob_eq, show reciprocalCount cycle = 0 by decide]
  norm_num

example : symmetricSwapProb involution = 1 := by
  rw [symmetric_swap_prob_eq, show reciprocalCount involution = 4 by decide]
  norm_num

#print axioms symmetric_swap_prob_eq
#print axioms one_query_swap_separation
