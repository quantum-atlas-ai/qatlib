/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CommutingLLL13.NativeFix.Actual
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.AmplitudeSearch.Amplification.NativeMinimumConstructionDefs
public import Qatlib.Concepts.AmplitudeSearch.Amplification.NativeMinimumConstruction
public import Qatlib.Concepts.AmplitudeSearch.Amplification.NativeMinimumAmplificationComparison
public import Qatlib.Concepts.AmplitudeSearch.Amplification.NativeMinimumFairBitProducer
public import Qatlib.Concepts.AmplitudeSearch.Amplification.NativeMinimumSourceCalibration

@[expose] public section

open Qatlib.Papers.CommutingLLL13.NativeFix

namespace QatlibTests.SearchStoppingCompletionCoreRegression
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.AmplitudeSearch.Amplification.ThresholdLedger
open Qatlib.Concepts.AmplitudeSearch.InterruptMin.PlannedRetry
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.AmplitudeSearch.Amplification.Experiment
open Qatlib.Concepts.AmplitudeSearch.Amplification.PublicProgramLedger
open Qatlib.Concepts.AmplitudeSearch.Amplification.RankedCallLaw
open Qatlib.Concepts.AmplitudeSearch.Amplification.SortedRankedTable
open Qatlib.Concepts.AmplitudeSearch.Amplification.ThresholdOutcome
open Qatlib.Concepts.AmplitudeSearch.InterruptMin

/-!
# Strict consumer for the native Minimum construction

This file is the strict consumer of the native Minimum construction package.
It imports the new implementation directly, so the root test aggregate
actually loads the new declarations, and the whole-project axiom audit sees
them.

The consumer exercises the new statements on

* a table **with repeated values** (ties), which the source's strict
  comparison must handle without assuming distinctness;
* the **boundary case `N = 1`**, where the table has a single entry;
* the **failure and budget branches**: the source's printed deadline against
  the library's charged deadline, and the independent-repetition strategy at
  `c = 1, 2, 3`;
* the **declared resources**: the producer's fair-bit ledger.

Nothing here is a new theorem about the Minimum algorithm; the mathematical
content is in `NativeMinimumConstruction.lean`.
The word PMFs are not yet the law of an
instrumented fair-bit sampler; ledger tests below only read assigned fields.
Returned charged-run balances are not spending, and their bounds do not
establish equal source-clock cost.
-/

set_option autoImplicit false

namespace SearchStoppingCompletionRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.AmplitudeSearch.InterruptMin.AQuantumAlgorithmForFindingTheMinimum1999
open scoped ENNReal BigOperators Classical

/-- A table with repeated values: `0, 1, 0, 2`.  Ties are allowed by the
source's strict comparison. -/
def tiedTable : Fin 4 → ℕ :=
  fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 0 else 2

/-- A table without ties: `0, 1, 2`. -/
def strictTable : Fin 3 → ℕ := fun i => i.val

/-- The source's printed constant, with the source's own
decimal coefficients, at the boundary table `N = 1`. -/
theorem source_constant_at_one : sourceTimeout 1 = (45 / 2 : ℝ) := by
  simp [sourceTimeout, binaryLog, Real.log_one]

/-- The native rounding of the source's constant never
falls below the printed constant, for every nonempty table. -/
theorem source_deadline_rounds_up :
    sourceTimeout 1 ≤ (sourceDeadline 1 : ℝ) := sourceDeadline_ge 1

/-- The source's Theorem 1, in the source's own clock,
holds for a table with ties. -/
theorem source_success_on_ties :
    ∃ p : ℝ, HasSum (fun x : Fin 4 × List (SearchTrace 4) =>
        if (sourceBBHTLaw (SortedRankedTable.ofTable tiedTable).indexOfRank
              (by norm_num : 0 < 4)).runClock x.2 ≤ sourceTimeout 4
        then (sourceBBHTLaw (SortedRankedTable.ofTable tiedTable).indexOfRank
                (by norm_num : 0 < 4)).initialMass (SortedRankedTable.ofTable tiedTable).skip x
        else 0) p ∧ (1 / 2 : ℝ) ≤ p ∧ p ≤ 1 :=
  source_timeout_success tiedTable (by norm_num)

/-- The source's Theorem 1 also holds at the boundary
`N = 1`. -/
theorem source_success_at_one :
    ∃ p : ℝ, HasSum (fun x : Fin 1 × List (SearchTrace 1) =>
        if (sourceBBHTLaw (SortedRankedTable.ofTable (fun _ => (0 : ℕ))).indexOfRank
              (by norm_num : 0 < 1)).runClock x.2 ≤ sourceTimeout 1
        then (sourceBBHTLaw (SortedRankedTable.ofTable (fun _ => (0 : ℕ))).indexOfRank
                (by norm_num : 0 < 1)).initialMass
                (SortedRankedTable.ofTable (fun _ => (0 : ℕ))).skip x
        else 0) p ∧ (1 / 2 : ℝ) ≤ p ∧ p ≤ 1 :=
  source_timeout_success (fun _ => (0 : ℕ)) (by norm_num)

/-- The source's printed deadline is strictly smaller than
the library's charged deadline: the two constants are different numbers. -/
theorem source_deadline_below_charged :
    sourceDeadline 1 < chargedBudget 1 := source_deadline_lt_charged_budget 1 (by norm_num)

/-- The same statement for a four-element table. -/
theorem source_deadline_below_charged_four :
    sourceDeadline 4 < chargedBudget 4 := source_deadline_lt_charged_budget 4 (by norm_num)

/-- The producer's word width covers every threshold. -/
theorem producer_width_covers : 1 ≤ thresholdWords 1 := thresholdWords_ge 1 (by norm_num)

/-- The accepted words are exactly the thresholds. -/
theorem producer_accepted_words :
    Fintype.card {w : Fin (thresholdWords 4) // w.val < 4} = 4 := card_accepted 4 (by norm_num)

/-- The rejected words are the excess above `N`. -/
theorem producer_rejected_words :
    Fintype.card {w : Fin (thresholdWords 4) // 4 ≤ w.val} = thresholdWords 4 - 4 :=
  card_rejected 4 (by norm_num)

/-- The charged model draws its initial threshold
uniformly: the law the producer reproduces. -/
theorem producer_matches_frozen_initial :
    (Qatlib.Concepts.AmplitudeSearch.InterruptMin.iterationPMF 4 (by norm_num) (0 : Fin 4)).toReal = 1 / 4 :=
  threshold_matches_frozen_initial 4 (by norm_num) 0

/-- The native ledger of a producer run: the fair bits read
are the width times the draws consumed. -/
theorem producer_ledger :
    (ThresholdLedger.ofRun 4 3 3 1 (by omega)).totalBits = thresholdWidth 4 * 3 :=
  ledger_total_bits 4 3 3 1 (by omega)

/-- The ledger's rejection count never exceeds the number
of consumed draws. -/
theorem producer_ledger_consistent :
    (ThresholdLedger.ofRun 4 3 3 1 (by omega)).rejections ≤
      (ThresholdLedger.ofRun 4 3 3 1 (by omega)).draws :=
  (ThresholdLedger.ofRun 4 3 3 1 (by omega)).rejections_le

/-- One independent run fails with probability exactly the
failure probability of one charged run. -/
theorem independent_runs_exact_one :
    CostedLaw.event (independentRunsLaw tiedTable (by norm_num) 1) (chargedFailureEvent tiedTable) =
      (CostedLaw.event (chargedInitialPMF tiedTable (by norm_num) (chargedBudget 4))
        (chargedFailureEvent tiedTable)) ^ 1 :=
  independent_runs_failure_exact tiedTable (by norm_num) 1 (by norm_num)

/-- Two independent runs fail with probability exactly the
square of the failure probability of one charged run. -/
theorem independent_runs_exact_two :
    CostedLaw.event (independentRunsLaw tiedTable (by norm_num) 2) (chargedFailureEvent tiedTable) =
      (CostedLaw.event (chargedInitialPMF tiedTable (by norm_num) (chargedBudget 4))
        (chargedFailureEvent tiedTable)) ^ 2 :=
  independent_runs_failure_exact tiedTable (by norm_num) 2 (by norm_num)

/-- Three independent runs fail with probability exactly
the cube of the failure probability of one charged run. -/
theorem independent_runs_exact_three :
    CostedLaw.event (independentRunsLaw tiedTable (by norm_num) 3) (chargedFailureEvent tiedTable) =
      (CostedLaw.event (chargedInitialPMF tiedTable (by norm_num) (chargedBudget 4))
        (chargedFailureEvent tiedTable)) ^ 3 :=
  independent_runs_failure_exact tiedTable (by norm_num) 3 (by norm_num)

/-- The sum of returned remaining balances is bounded by `c` times the
charged budget. Despite the historical theorem name, this is not spend. -/
theorem independent_runs_total_cost :
    ∀ x ∈ (independentRunsLaw tiedTable (by norm_num) 3).support, x.2 ≤ 3 * chargedBudget 4 :=
  independent_runs_bounded tiedTable (by norm_num) 3

/-- The returned remaining balance is bounded by the input charged budget.
This does not establish equal total source cost. -/
theorem single_long_run_total_cost :
    ∀ x ∈ (chargedInitialPMF tiedTable (by norm_num) (3 * chargedBudget 4)).support,
      x.2 ≤ 3 * chargedBudget 4 :=
  single_long_run_bounded tiedTable (by norm_num) 3

/-- The source's comparative sentence is exactly the tail
condition, on a table without ties. -/
theorem comparison_is_tail_condition :
    chargedInitialSuccess strictTable (2 * chargedBudget 3) ≥
        1 - (1 - chargedInitialSuccess strictTable (chargedBudget 3)) ^ 2
      ↔ (1 - chargedInitialSuccess strictTable (2 * chargedBudget 3))
          ≤ (1 - chargedInitialSuccess strictTable (chargedBudget 3)) ^ 2 :=
  amplification_comparison_is_a_tail_condition strictTable (by norm_num) 2 (by norm_num)

/-- The producer's per-draw law: an accepted threshold
carries the fair-word mass `2^{-⌈lg N⌉}`, because the accepted words are exactly
the `N` words below `N` of the `2^{⌈lg N⌉}` fair words. -/
theorem producer_round_law_some :
    ((thresholdRoundLaw 4) (some 0)).toReal = 1 / (2 ^ thresholdWidth 4 : ℝ) :=
  thresholdRoundLaw_some_mass 4 (by norm_num) 0

/-- The per-draw rejection mass: the words that are not
below `N` are exactly the rejected ones. -/
theorem producer_round_law_none :
    ((thresholdRoundLaw 4) (none : Option (Fin 4))).toReal
      = ((thresholdWords 4 - 4 : ℕ) : ℝ) / (thresholdWords 4 : ℝ) :=
  thresholdRoundLaw_none_mass 4 (by norm_num)

/-- The run-level law: an accepted outcome that reports `n`
rejected draws carries probability `q^n · 2^{-⌈lg N⌉}` with `q` the per-draw
rejection probability. -/
theorem producer_run_law_accepted :
    ((thresholdRunLaw 4 3)
        (ThresholdOutcome.accepted 0 ⟨2, by norm_num⟩ : ThresholdOutcome 4 3)).toReal
      = thresholdRejectProb 4 ^ 2 * (1 / (2 ^ thresholdWidth 4 : ℝ)) :=
  thresholdRunLaw_accepted_mass 4 (by norm_num) 3 0 ⟨2, by norm_num⟩

/-- The failure budget: the exhausted rejection branch of a
run bounded to `r` draws carries probability `q^r`. -/
theorem producer_run_law_failed :
    ((thresholdRunLaw 4 3) (ThresholdOutcome.failed : ThresholdOutcome 4 3)).toReal
      = thresholdRejectProb 4 ^ 3 :=
  thresholdRunLaw_failed_mass 4 (by norm_num) 3

/-- The two calibers over a list of outer calls differ by
exactly the rounded initialization and the verification query of every call. -/
theorem charged_caliber_gap :
    (chargedCostTotal 4 [] : ℝ) = sourceDurationTotal 4 []
      + (↑(([] : List (SearchTrace 4)).length) : ℝ) * (initCharge 4 : ℝ)
      + (List.map (fun x : SearchTrace 4 =>
          ((x.1 + 1 : ℕ) : ℝ)) []).sum :=
  charged_cost_total_eq_source_total_plus' 4 []

/-- The source's comparative sentence is exact at `c = 1`:
the long run at the budget is the single independent run. -/
theorem comparison_at_one :
    chargedInitialSuccess tiedTable (1 * chargedBudget 4) ≥
        1 - (1 - chargedInitialSuccess tiedTable (chargedBudget 4)) ^ 1 :=
  amplification_condition_at_one tiedTable (by norm_num)

/-- From `c = 3` on, the independent-repetition bound
`1 - 2^{-c}` is strictly stronger than the long-run bound
`1 - 1/(2c)`: the two bounds are not interchangeable, and the source's
comparative sentence cannot be read off them. -/
theorem amplification_bounds_separated : (2 : ℕ) ^ 3 > 2 * 3 :=
  two_pow_gt_two_mul_nat 3 (by norm_num)

/-- The marginal identity: at a fixed threshold, the
producer's run law summed over the rejection count carries mass
`(1 - q^r) / N`.  On `N = 4` the accepted threshold is uniform, so the mass is
one quarter of the acceptance probability. -/
theorem producer_marginal_identity :
    (∑ n : Fin 3,
      ((thresholdRunLaw 4 3) (ThresholdOutcome.accepted 0 n : ThresholdOutcome 4 3)).toReal)
      * 4 = 1 - thresholdRejectProb 4 ^ 3 :=
  thresholdRunLaw_accepted_marginal 4 (by norm_num) 3 0

/-- The marginal law is the uniform initial choice,
scaled by the acceptance probability: the pointwise comparison the producer
has to reproduce. -/
theorem producer_marginal_matches_frozen_uniform :
    (∑ n : Fin 3,
      ((thresholdRunLaw 4 3) (ThresholdOutcome.accepted 0 n : ThresholdOutcome 4 3)).toReal)
      = (1 - thresholdRejectProb 4 ^ 3)
        * (Qatlib.Concepts.AmplitudeSearch.InterruptMin.iterationPMF 4 (by norm_num) (0 : Fin 4)).toReal :=
  thresholdRunLaw_accepted_matches_frozen_initial 4 (by norm_num) 3 0

/-- The total accepted mass is the complement of the
failure budget. -/
theorem producer_accepted_total_mass :
    (∑ i : Fin 4, ∑ n : Fin 3,
      ((thresholdRunLaw 4 3) (ThresholdOutcome.accepted i n : ThresholdOutcome 4 3)).toReal)
      = 1 - thresholdRejectProb 4 ^ 3 :=
  thresholdRunLaw_accepted_total 4 (by norm_num) 3

/-- The producer's run law is a probability distribution:
accepted mass plus failure budget is one. -/
theorem producer_run_law_total_mass :
    (∑ i : Fin 4, ∑ n : Fin 3,
      ((thresholdRunLaw 4 3) (ThresholdOutcome.accepted i n : ThresholdOutcome 4 3)).toReal)
      + ((thresholdRunLaw 4 3) (ThresholdOutcome.failed : ThresholdOutcome 4 3)).toReal = 1 :=
  thresholdRunLaw_total_mass 4 (by norm_num) 3

/-- The interrupted interface: a measured threshold that
already holds a minimum drives the interrupted executor to success with
probability one.  On `tiedTable` the index `0` carries the value `0`, which is
a minimum of the table. -/
theorem producer_feeds_interrupted :
    interruptedMinimumSuccessWithInit tiedTable (initCharge 4) (chargedBudget 4) 0 = 1 :=
  producer_threshold_feeds_interrupted tiedTable (by norm_num) (chargedBudget 4) 0
    (by intro j; simp [tiedTable])

/-- The unified ledger carries the charged query
cost of the search, alongside the producer's own fair bits. -/
theorem unified_ledger_carries_charged :
    (PublicProgramLedger.ofRun 4 3 3 1 (by omega) (chargedCostTotal 4 [])).chargedCost
      = chargedCostTotal 4 [] :=
  unified_ledger_carries_frozen_charged_cost 4 3 3 1 (by omega) []

/-- Expand the assigned bit-plus-workspace field. This is not a claim that
workspace is random bits or that search consumes no classical randomness. -/
theorem unified_ledger_randomness :
    (PublicProgramLedger.ofRun 4 3 3 1 (by omega) (chargedCostTotal 4 [])).totalRandomness
      = thresholdWidth 4 * 3 + (thresholdWidth 4 + thresholdWidth 2) :=
  unified_ledger_randomness_is_producer 4 3 3 1 (by omega) (chargedCostTotal 4 [])

/-- The real numerical gap, in the reals: for `c = 3` the
independent-repetition bound `1 - 2^{-c}` is strictly stronger than the
long-run bound `1 - 1/(2c)`. -/
theorem amplification_real_gap :
    (1 - 1 / (2 * 3 : ℝ)) < 1 - (1 / 2 : ℝ) ^ 3 :=
  independent_bound_strictly_exceeds_long_bound 3 (by norm_num)

/-- The source's comparative sentence is a *strict* tail
condition. -/
theorem comparison_is_strict_tail_condition :
    (chargedInitialSuccess strictTable (2 * chargedBudget 3) >
        1 - (1 - chargedInitialSuccess strictTable (chargedBudget 3)) ^ 2)
      ↔ (1 - chargedInitialSuccess strictTable (2 * chargedBudget 3))
          < (1 - chargedInitialSuccess strictTable (chargedBudget 3)) ^ 2 :=
  amplification_domination_strict strictTable (by norm_num) 2 (by norm_num)

/-- The comparison demands strictly more than the
long-run bound: if the source's sentence holds, the long run's success
probability is above `1 - 1/(2c)`. This test checks only that conditional
statement; it neither proves nor refutes its antecedent on this table. -/
theorem comparison_exceeds_frozen_long_bound :
    (chargedInitialSuccess strictTable (3 * chargedBudget 3) >
        1 - (1 - chargedInitialSuccess strictTable (chargedBudget 3)) ^ 3)
      → 1 - 1 / (2 * 3 : ℝ) < chargedInitialSuccess strictTable (3 * chargedBudget 3) :=
  amplification_comparison_exceeds_frozen_long_bound strictTable (by norm_num) 3 (by norm_num)

end SearchStoppingCompletionRegression

end QatlibTests.SearchStoppingCompletionCoreRegression
