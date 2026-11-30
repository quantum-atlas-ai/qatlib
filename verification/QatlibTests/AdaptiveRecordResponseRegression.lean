/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.ResponseBound.AdaptiveBound.FixedWordComparison
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adaptive record response consumers

The one-qubit execution gives an exact, nonconstant response with a strict expected query
advantage. A two-dimensional Euclidean target also witnesses a positive zero-query error bound.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.ResponseBound.AdaptiveBound
open scoped Matrix.Norms.L2Operator

namespace QatlibTests.AdaptiveRecordResponse

/-- The two realized responses differ by one half. -/
theorem adaptive_response_gap :
    recordResponse (BitFlip.access true) BitFlip.adaptive BitFlip.preparation BitFlip.adaptivePayoff -
      recordResponse (BitFlip.access false) BitFlip.adaptive BitFlip.preparation
        BitFlip.adaptivePayoff = 1 / 2 := by
  rw [(BitFlip.responses true).1, (BitFlip.responses false).1]
  norm_num [BitFlip.target]

/-- On either input, the two exact implementations have an expected cost gap of three quarters. -/
theorem exact_implementation_cost_gap (x : Bool) :
    mixedExpectedQueries (BitFlip.access x) BitFlip.fixed BitFlip.preparation -
      mixedExpectedQueries (BitFlip.access x) BitFlip.adaptive BitFlip.preparation = 3 / 4 := by
  rw [(BitFlip.expected_costs x).1, (BitFlip.expected_costs x).2]
  norm_num

/-- No query-free word can achieve error one eighth on the same target means. -/
theorem subthreshold_fixed_word (word : List (Step (Fin 2))) (tail : ObservedCircuit (Fin 2))
    (htail : observedQueryBudget tail = 0)
    (hP : observedWellFormed (fixedWordCircuit word tail))
    (herror : ∀ x, ‖recordResponse (BitFlip.access x) (fixedWordCircuit word tail)
      BitFlip.preparation BitFlip.fixedPayoff - BitFlip.target x‖ ≤ 1 / 8) :
    1 ≤ fixedWordQueries word :=
  BitFlip.fixed_word_queries_pos word tail htail hP _ BitFlip.preparation_posSemidef
    BitFlip.preparation_trace _ (R := 1) zero_lt_one BitFlip.fixed_payoff_norm (by norm_num) herror

/-- The expected-query bound remains strictly positive at error one eighth for the realized
adaptive circuit, on both distinct oracles. -/
theorem nonzero_expected_budget :
    0 < min (mixedExpectedQueries (BitFlip.access true) BitFlip.adaptive BitFlip.preparation)
      (mixedExpectedQueries (BitFlip.access false) BitFlip.adaptive BitFlip.preparation) := by
  have hε (x : Bool) : ‖recordResponse (BitFlip.access x) BitFlip.adaptive BitFlip.preparation
      BitFlip.adaptivePayoff - BitFlip.target x‖ ≤ 1 / 8 := by
    rw [(BitFlip.responses x).1, sub_self, norm_zero]
    norm_num
  have h := expected_queries_ge_of_accurate BitFlip.access BitFlip.target BitFlip.adaptive
    BitFlip.adaptive_well_formed BitFlip.preparation BitFlip.preparation_posSemidef
    BitFlip.preparation_trace BitFlip.adaptivePayoff zero_lt_one BitFlip.adaptive_payoff_norm
    hε true false BitFlip.access_distance_pos
  exact lt_of_lt_of_le (div_pos (by norm_num [BitFlip.target, Real.norm_eq_abs])
    (mul_pos (by norm_num) BitFlip.access_distance_pos)) h

/-- A unit vector in a genuine two-dimensional Euclidean space. -/
noncomputable def unitVector : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- The target takes two distinct values in that space. -/
noncomputable def vectorTarget (x : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if x then unitVector else 0

/-- Any zero-query circuit misses at least one of the two vector targets by one half
in Euclidean norm, even with an arbitrary bounded vector decoder. -/
theorem euclidean_zero_query_error (P : ObservedCircuit (Fin 2))
    (hP : observedWellFormed P) (hT : observedQueryBudget P ≤ 0)
    (payoff : List (ℕ × ℕ) → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ h, ‖payoff h‖ ≤ 1) :
    1 / 2 ≤ max ‖recordResponse (BitFlip.access true) P BitFlip.preparation payoff -
        vectorTarget true‖ ‖recordResponse (BitFlip.access false) P BitFlip.preparation payoff -
        vectorTarget false‖ := by
  have h := worst_pair_error_ge BitFlip.access vectorTarget P hP BitFlip.preparation
    BitFlip.preparation_posSemidef BitFlip.preparation_trace payoff zero_lt_one hp hT true false
  simpa [vectorTarget, unitVector] using h

end QatlibTests.AdaptiveRecordResponse
