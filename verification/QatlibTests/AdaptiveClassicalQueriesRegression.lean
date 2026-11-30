/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonlinBool08.MainResults.AdaptiveClassicalQueries

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.NonlinBool08.MainResults
open Qatlib.Papers.NonlinBool08.MainResults.BentCore

example (π : Equiv.Perm (BVec 1)) (w : Fin 2 → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hnorm : ∑ r, w r = 1)
    (trees : Fin 2 → AdaptiveTree (StrongQuery 1) (BVec 1 × BVec 1) 1) :
    ∃ s, successWeight π w trees s ≤ 1 / 2 := by
  by_contra! h
  have := strong_query_bound_of_success π w hw hnorm trees h
  omega

example : (AdaptiveTree.ask () (fun b => .stop b) : AdaptiveTree Unit (ZMod 2) 1).run
    (fun _ => 1) = 1 := rfl
