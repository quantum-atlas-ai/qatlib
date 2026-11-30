/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.WildcardSrch12.MainResults.GroupTestingAttempt

set_option warningAsError true

open Qatlib.Papers.WildcardSrch12.MainResults
open Qatlib.Papers.WildcardSrch12.MainResults
open Qatlib.Foundations.PureStateMath

/-- A two-mark input with one known position is read out and verified in two
queries. Both bits of this input are marked. -/
theorem groupTestingAttemptTwoMarks :
    let x : BitStr 2 := fun _ => true
    let known : Finset (Fin 2) := {0}
    let sample : BitStr 2 := fun _ => true
    let z := embedOn x (maskSet known sample)
    attemptState (cgtReply x) known sample = Ket z ∧
      verifyCandidate (cgtReply x) known z = (insert 1 known, 1) := by
  let x : BitStr 2 := fun _ => true
  let known : Finset (Fin 2) := {0}
  let sample : BitStr 2 := fun _ => true
  have hi : (1 : Fin 2) ∈ remaining x known := by decide +kernel
  have hs : ∀ j ∈ remaining x known, sample j = true ↔ j = 1 := by decide +kernel
  exact isolated_attempt_adds x known sample 1 hi hs
