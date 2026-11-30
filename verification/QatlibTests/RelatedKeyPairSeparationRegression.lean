/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QRelatedKey13.MainResults.HidingFunction.PairSeparation

/-!
# Transcript pair separation consumer

A constant key-to-transcript map on a one-bit key space still satisfies the
promise for the nonzero mask, since there is only one XOR pair.
-/

set_option warningAsError true

open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Papers.QRelatedKey13.MainResults.SourceModel
open Qatlib.Papers.QRelatedKey13.MainResults.HidingFunction

private def constantTranscript : CipherTuple 1 1 1 := fun _ m => m

example : BooleanSimonPromise (encodedRelatedKeyHidingFunction constantTranscript 0 (fun _ => 1))
    (fun _ => 1) := by
  apply (separates_cipher_pairs_iff _ _ _).mp
  apply separates_cipher_pairs_of_transcript_collision
  intro x y _
  have h : ∀ a b : BooleanVec 1, a = b ∨ a = b + (fun _ => 1) := by decide
  exact h x y

#print axioms separates_cipher_pairs_iff
#print axioms unique_target_transcript_insufficient
