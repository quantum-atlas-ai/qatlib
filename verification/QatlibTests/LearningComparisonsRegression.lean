/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LearnQuery04.OracleCompare

set_option warningAsError true

open Qatlib.Papers.LearnQuery04

example {X : Type} (f : X → Bool) (x : X) :
    membershipQuery f (x, false) = (x, f x) :=
  membership_query_blank f x

example {X : Type} (mass : X → ℝ) (f : X → Bool) (x : X) (hx : 0 ≤ mass x) :
    exampleAmplitude mass f x (f x) ^ 2 = mass x := by
  simpa using example_born_eq mass f x (f x) hx

example {C X : Type} [DecidableEq C] (label : C → X → Bool) (pick : Finset C → X)
    (initial : Finset C) (target : C) (hmem : target ∈ initial) (γ : ℝ) (hγ : γ ≤ 1)
    (hsplit : ∀ S ⊆ initial, 2 ≤ S.card → γ ≤ splitFraction label S (pick S))
    (t : ℕ) (hbudget : Real.log (initial.card : ℝ) ≤ (t : ℝ) * γ) :
    candidatesAfter label pick target initial t = {target} :=
  identify_of_log_query_budget label pick initial target hmem γ hγ hsplit t hbudget
