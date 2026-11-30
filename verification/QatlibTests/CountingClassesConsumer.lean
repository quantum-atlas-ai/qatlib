/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CountingClasses.CountingClasses.StockmeyerBuckets
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option warningAsError true

/-!
# Ordinary-module counting class consumers

A finite machine reads the input-length marker and the first witness bit. Its two input cases
produce an exact majority tie and a strict majority. The same verifier feeds a concrete affine
hash query, and a separate dense set exercises the rescaling branch of the counting algorithm.
-/

namespace Tests.CountingClassesConsumer

open Qatlib.Concepts.CountingClasses
open Qatlib.Concepts.CountingClasses.ClassTransport
  (CcProgram ccZeroOracle ccResult ccTime ccRun ccStep ccInit)

/-- Branch on the input marker, then on the first witness bit for the empty input. -/
private def markerProgram : CcProgram 4 where
  states := ![.branch 3 1, .moveR 2, .branch 3 4, .accept, .reject]

/-- The verifier uses two witness bits at every input length and halts in three steps. -/
private def markerVerifier : Verifier where
  states := 4
  program := markerProgram
  time := ⟨3, 0⟩
  width := ⟨2, 0⟩
  halts := by
    intro oracle coins tape
    cases tape with
    | nil => simp [Clock.atLength, markerProgram, ccResult, ccTime, ccRun, ccStep, ccInit]
    | cons a tail =>
      cases tail with
      | nil =>
        cases a <;> simp [Clock.atLength, markerProgram, ccResult, ccTime, ccRun, ccStep, ccInit]
      | cons b tail =>
        cases a <;> cases b <;>
          simp [Clock.atLength, markerProgram, ccResult, ccTime, ccRun, ccStep, ccInit]

example : markerVerifier.count ccZeroOracle [] = 2 := by decide +kernel

example : markerVerifier.count ccZeroOracle [true] = 4 := by decide +kernel

example : InPH ccZeroOracle (fun x => 0 < markerVerifier.count ccZeroOracle x) :=
  np_in_ph _ ((np_iff_sharp_p_support _ _).mpr
    ⟨markerVerifier.count ccZeroOracle, ⟨markerVerifier, fun _ => rfl⟩, fun _ => Iff.rfl⟩)

example : markerVerifier.complement.count ccZeroOracle [true] = 0 := by decide +kernel

/-- The PP predicate uses a strict threshold and therefore excludes the tie input. -/
private def markerMajority (x : List Bool) : Prop :=
  2 * markerVerifier.count ccZeroOracle x > 2 ^ markerVerifier.width.atLength x.length

example : InPP ccZeroOracle markerMajority := ⟨markerVerifier, fun _ => Iff.rfl⟩

example : ¬ markerMajority [] ∧ markerMajority [true] := by
  unfold markerMajority
  decide +kernel

/-- Evaluate the oracle extensionally for a small finite test instance. -/
private def answer {n : ℕ} (S : Finset (BinaryVector n)) (q : BucketQuery n) : Bool :=
  decide (q.threshold ≤ (zeroBucket S q.seed).card)

/-- The finite test implementation answers the witness-certificate predicate exactly. -/
private theorem answer_correct {n : ℕ} (S : Finset (BinaryVector n)) (q : BucketQuery n) :
    answer S q = true ↔ q.HasCertificate S := by
  rw [bucket_certificate_iff]
  simp [answer]

/-- The zero-offset identity matrix defines a concrete affine hash. -/
private def identitySeed (n : ℕ) : AffineSeed n n :=
  (0, fun i j => if i = j then 1 else 0)

example : estimateCount (answer (Finset.univ : Finset (BinaryVector 2))) 3
    (identitySeed 2) = 4 := by decide +kernel

example : estimateCount (answer (Finset.univ : Finset (BinaryVector 2))) 3
    (0 : AffineSeed 2 2) = 0 := by decide +kernel

example : estimateCount (answer (∅ : Finset (BinaryVector 2))) 3
    (identitySeed 2) = 0 := by decide +kernel

example : (querySchedule 3 (identitySeed 2)).length = 9 := query_schedule_length 3 _

example : (BucketQuery.encode ⟨2, identitySeed 2, 3⟩).length = 13 := by
  exact bucket_query_encode_length (⟨2, identitySeed 2, 3⟩ : BucketQuery 2)

example : uniformFraction (fun s : AffineSeed 2 2 =>
    (1 / 2 : ℝ) * markerVerifier.count ccZeroOracle [] <
      |(estimateCount (answer (markerVerifier.binaryWitnesses ccZeroOracle [])) 1536 s : ℝ) -
        markerVerifier.count ccZeroOracle []|) ≤ 1 / 16 := by
  have h := stockmeyer_verifier_count markerVerifier ccZeroOracle [] _
    (answer_correct _) 768 (by decide) (1 / 2) (1 / 16) (by norm_num) (by norm_num)
    (by norm_num [markerVerifier, Clock.atLength])
  exact h

#print axioms count_pos_iff
#print axioms np_iff_sharp_p_support
#print axioms np_iff_sigma_one
#print axioms sigma_complement_in_pi
#print axioms pp_reduces_to_exact_count
#print axioms eval_seed_pair_surjective
#print axioms affine_hash_pair_fraction
#print axioms zero_bucket_variance_le
#print axioms bucket_certificate_iff
#print axioms threshold_language_iff_check
#print axioms query_schedule_length
#print axioms bucket_query_encode_length
#print axioms scheduled_query_bit_length_le
#print axioms stockmeyer_threshold_estimate
#print axioms stockmeyer_inverse_parameters
#print axioms stockmeyer_verifier_count
#print axioms stockmeyer_uniform_verifier

end Tests.CountingClassesConsumer
