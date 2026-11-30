/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MultiMIT08.MarkedWalk
import Qatlib.Papers.MultiMIT08.JohnsonWalk

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.SubsetSumQuery.Exchange
open Qatlib.Concepts.SubsetSumQuery.WalkLedger
open Qatlib.Papers.MultiMIT08.MarkedWalk
open Qatlib.Papers.MultiMIT08.JohnsonWalk

/-- Four indices and two-element vertices give two choices on the oriented side. -/
example : (oriented 2 (0 : Fin 4) 1).card = 2 := by
  rw [oriented_card (by decide : (0 : Fin 4) ≠ 1) (by decide)]
  decide

/-- The full setup and update use 51 additive calls, while checks use five evaluations. -/
example : walkBill 3 4 7 5 = ⟨51, 5⟩ := rfl

example : sumSetup ([1, 2, 3] : List ℤ) = (6, 2) := rfl

#print axioms coset_escape_card
#print axioms markedMass_ge
#print axioms productKernel_uniform
#print axioms query_bounds
#print axioms balanced_slots
