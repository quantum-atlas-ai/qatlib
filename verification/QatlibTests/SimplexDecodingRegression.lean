/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SimplexDec98.MainResults.Plurality
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.SimplexDec98.MainResults
open scoped BigOperators

namespace QatlibTests.SimplexDecodingRegression

private def sent : BinaryVector 3 := basisVector 0 + basisVector 2
private def received : Word 3 := fun v => if v = 0 then 1 else encode sent v

private theorem received_distance : hammingDist received (encode sent) = 1 := by
  change (Finset.univ.filter fun v => received v ≠ encode sent v).card = 1
  rw [show (Finset.univ.filter fun v => received v ≠ encode sent v) = {0} from by
    ext v
    by_cases h : v = 0
    · subst v
      simp [received, encode_zero_column]
    · simp [received, h]]
  rfl

example : sampleProbability received sent = 9 / 16 := by
  rw [sample_probability_eq, amplitude, received_distance, block_length_eq_pow]
  norm_num

example (u : BinaryVector 3) (hu : sent ≠ u) :
    1 / 4 ≤ sampleProbability received sent - sampleProbability received u := by
  have h := sample_probability_gap received hu (θ := 1 / 8) (by norm_num) (by
    rw [received_distance, block_length_eq_pow]
    norm_num)
  norm_num at h
  exact h

example : (∀ u : BinaryVector 3, ∑ v, (0 : Word 3) v * encode u v = 0) :=
  (dual_iff_syndrome_zero (0 : Word 3)).2 (by
    funext i
    simp [syndrome])

example :
    ((List.replicate 7 (samplingCircuit 3)).map
      Qatlib.Foundations.QueryWordCore.Circuit.QueryCount).sum = 7 ∧
    ((List.replicate 7 (valuePhaseCircuit 3)).map
      Qatlib.Foundations.QueryWordCore.Circuit.QueryCount).sum = 14 :=
  repeated_query_counts 3 7

example : (jointTrialLaw received 7).real {x | plurality x ≠ sent} ≤
    8 * Real.exp (-(7 : ℝ) / 32) := by
  have h := repeated_decoding_error (t := 7) (by decide) received sent (θ := 1 / 8)
    (by norm_num) (by
      rw [received_distance, block_length_eq_pow]
      norm_num)
  norm_num [block_length_eq_pow] at h ⊢
  exact h

end QatlibTests.SimplexDecodingRegression
