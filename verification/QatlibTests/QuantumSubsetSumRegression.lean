/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumSum13.SubsetWalk

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.JoinWalk.SortedJoin
open Qatlib.Concepts.JoinWalk.LeafSampling
open Qatlib.Papers.QuantumSum13.SubsetWalk

/-- The second left row matches the first right row and both payloads survive. -/
example :
    scan (fun a : ℕ × Bool => a.1) id 4 [(1, false), (3, true)] [3, 8] =
      (some ((3, true), 3), 2) := by decide

/-- An inclusive weight bound of two gives three choices, as does the target band. -/
example : Fintype.card (TypicalInput 1 4 6) = 9 := by
  rw [typicalInput_card]
  decide

example (t : ℝ) (ht : 0 < t) : updateBudget (t ^ 9) (t ^ 8) 4 = t ^ 8 :=
  balance_updates t ht 4

#print axioms scan_bound_and_complete
#print axioms sorted_split_decides
#print axioms johnson_single_exchange
#print axioms independent_leaf_mass
#print axioms balance_updates
