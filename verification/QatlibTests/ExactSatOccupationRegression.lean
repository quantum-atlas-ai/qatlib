/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ExactSat15.MainResults.OccupationReduction

set_option warningAsError true
set_option autoImplicit false

open Qatlib.Papers.ExactSat15.MainResults

private def positiveClause : OccupationClauses 1 3 := fun _ _ => some false
private def negativeClause : OccupationClauses 1 1 := fun _ _ => some true

example : (occupationMatrix positiveClause).mulVec (fun _ => 1) = occupationRhs positiveClause 1 ∧
    ¬ OccupationSatisfied positiveClause 1 (fun _ => 1) := by
  constructor
  · funext a
    decide +revert
  · intro h
    have hbad := h 0
    change (3 : ℕ) = 1 at hbad
    omega

example : OccupationSatisfied negativeClause 1 (fun _ => 0) := by
  intro a
  decide +revert

#print axioms occupation_bbht
#print axioms occupation_bbht_empty
#print axioms occupation_scan_and_count
