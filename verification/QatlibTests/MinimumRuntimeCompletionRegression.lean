/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.AmplitudeSearch.Amplification.MinimumRuntimeRefined
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.Stopping
public import Qatlib.Concepts.StoppingCore.BranchCostCore.BranchCostExecution
public import Qatlib.Concepts.FairRandomBits.GeometricRetry

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.FairRandomBits.GeometricRetry
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Concepts.AdversaryBounds.AdvDuality.CappedFeedback
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridLeaf
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.AmplitudeSearch.Amplification.Experiment

/-!
# Strict regression for the minimum runtime continuation

This is the strict consumer of the minimum-runtime construction package.

Everything below is checked on *concrete* data:

* **the retry receipt is exact.**  With the fair coin, two failures at price
  `2` and one success at price `1` halt at the charge `5`, and the mass there
  is exactly `(1/2)² · (1/2)`;
* **the retry cost ledger is the charge label of the actual program**, so the
  resource and the probability are read on the same record;
* **the zero-price configuration is outside the positive-support model**, so
  the source-clock cutoff does not extend to it.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace QatlibTests.MinimumRuntimeCompletionRegression.Refined
open Matrix
open scoped BigOperators Classical ENNReal Classical
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution

/-- The fair coin of the concrete retry. -/
noncomputable def toyCoin : PMF Bool := PMF.uniformOfFintype' Bool

/-- **The retry receipt is exact on the concrete data.**  Two failures at price
`2` followed by one success at price `1` halt at the charge `5` with the mass
`(1/2)² · (1/2)`. -/
theorem toy_retry_exact_receipt :
    branchHaltJoint (branchRetryNext toyCoin 1 2) (.inr ()) true 5
      = (toyCoin false) ^ 2 * toyCoin true := by
  have h := Qatlib.Concepts.AmplitudeSearch.Amplification.clause6_retry_exact_receipt toyCoin 1 2 2 (by norm_num) (by norm_num)
  norm_num [RetryCostLedger, toyCoin, PMF.uniformOfFintype'_apply] at h ⊢
  exact h

/-- **The retry cost ledger is the charge of the actual program.** -/
theorem toy_retry_charge_is_the_ledger :
    branchHaltJoint (branchRetryNext toyCoin 1 2) (.inr ()) true (2 * 2 + 1)
      = (toyCoin false) ^ 2 * toyCoin true :=
  Qatlib.Concepts.AmplitudeSearch.Amplification.clause6_retry_charge_is_the_ledger toyCoin 1 2 2 (by norm_num) (by norm_num)

/-- **The zero-price configuration is outside the positive-support model.** -/
theorem toy_zero_price_is_outside :
    ¬ Qatlib.Concepts.StoppingCore.BranchCostCore.PositiveReceiptCost
        (O := Unit)
        (Qatlib.Concepts.StoppingCore.BranchCostCore.zeroCostLoop (O := Unit) ()) :=
  Qatlib.Concepts.AmplitudeSearch.Amplification.clause8_zero_price_is_outside_the_positive_support_model Unit ()

/-! ## The source's own cutoff and the single-longer-run comparison -/

/-- A concrete four-element table with a *strictly increasing* value order, so
that the minimum is attained at a unique index. -/
noncomputable def toyTable : Fin 4 → ℕ := fun i => i.val

/-- The concrete table is strictly increasing, so its minimum is at index `0`. -/
theorem toy_table_strictly_increasing : ∀ i j : Fin 4, i < j → toyTable i < toyTable j := by
  intro i j hij
  simp [toyTable]
  omega

/-- **The source's printed deadline is the source's own timeout.**  On the
concrete size the printed deadline is `22.5·√N + 1.4·lg²(N)`, it is twice the
mean budget, and the integer deadline of the program brackets it. -/
theorem toy_source_printed_deadline :
    sourceTimeout 4 = sourcePrintedDeadline 4 ∧
    sourcePrintedDeadline 4 = 2 * sourceMeanBudget 4 ∧
    sourcePrintedDeadline 4 ≤ (sourceIntegerDeadline 4 : ℝ) ∧
    (sourceIntegerDeadline 4 : ℝ) < sourcePrintedDeadline 4 + 1 := by
  refine ⟨(Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_source_timeout_is_the_printed_deadline 4).1,
    Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_printed_deadline_is_twice_the_mean_budget 4, ?_, ?_⟩
  · exact (Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_source_integer_deadline 4).1
  · exact (Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_source_integer_deadline 4).2

/-- **The source's own cutoff has real success of at least one half on the
concrete table.**  This is the source's printed deadline on the *actual* source
program, not on the corrected charged deadline. -/
theorem toy_source_cutoff_success_half :
    ∃ p : ℝ, HasSum (sourceCutoffSuccessFn toyTable (by norm_num)
      (sourcePrintedDeadline 4)) p ∧ 1 / 2 ≤ p ∧ p ≤ 1 :=
  Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_source_cutoff_success_half toyTable (by norm_num)

/-- **The cutoff mass and the cutoff success mass are the same function on the
concrete table.** -/
theorem toy_source_cutoff_fns_agree :
    sourceCutoffMassFn toyTable (by norm_num) (sourcePrintedDeadline 4)
      = sourceCutoffSuccessFn toyTable (by norm_num) (sourcePrintedDeadline 4) :=
  Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_source_cutoff_fns_agree toyTable (by norm_num) (sourcePrintedDeadline 4)

/-- **The source's cutoff is four times tighter than the corrected charged
deadline.**  On the concrete size the corrected program needs the four-fold
deadline, while the source's own program stops at the printed deadline, so the
two success bounds belong to two different programs. -/
theorem toy_source_cutoff_vs_corrected_deadline :
    chargedBudget 4 = Nat.ceil (4 * sourcePrintedDeadline 4) ∧
    (4 : ℝ) * sourcePrintedDeadline 4 ≤ (chargedBudget 4 : ℝ) ∧
    (sourceIntegerDeadline 4 : ℝ) < sourcePrintedDeadline 4 + 1 := by
  refine ⟨Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_source_cutoff_is_four_times_tighter_than_the_corrected_deadline 4, ?_,
    (Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_source_integer_deadline 4).2⟩
  rw [Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_source_cutoff_is_four_times_tighter_than_the_corrected_deadline 4]
  exact Nat.le_ceil (4 * sourcePrintedDeadline 4 : ℝ)

/-- **The actual failure probability of the independent runs is exact.**  On the
concrete table the two independent runs fail with mass exactly `f²`, where `f`
is the actual failure of a single run at the per-run budget. -/
theorem toy_independent_runs_failure_is_exact :
    CostedLaw.event (independentRunsPMF toyTable (by norm_num) 2)
        (fun x => ¬∀ j, toyTable x.1 ≤ toyTable j)
      = (CostedLaw.event (chargedInitialPMF toyTable (by norm_num) (chargedBudget 4))
        (fun x => ¬∀ j, toyTable x.1 ≤ toyTable j)) ^ 2 :=
  Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_independent_runs_failure_is_exact toyTable (by norm_num) 2 (by norm_num)

/-- **The single run of the aggregation is the single run of the program.**  The
`c = 1` case of the independent aggregation is the charged run itself, with no
placeholder index folded in. -/
theorem toy_independent_runs_single_is_the_run :
    independentRunsPMF toyTable (by norm_num) 1
      = chargedInitialPMF toyTable (by norm_num) (chargedBudget 4) := rfl

/-- **The actual failure value of the independent runs is `f^c`.** -/
theorem toy_independent_runs_failure_value :
    independentRunsFailure toyTable (by norm_num) 2
      = (singleRunFailure toyTable (by norm_num)) ^ 2 := rfl

/-- **The two strategies are compared at the same total cost.**  On the concrete
table the two independent runs and the single longer run spend the same total
budget, the single run's failure is at most one half, and the single longer run
succeeds with at least `1 − 1/4`. -/
theorem toy_single_longer_run_comparison :
    (2 : ℝ) * (chargedBudget 4 : ℝ) = (2 * chargedBudget 4 : ℕ) ∧
    singleRunFailure toyTable (by norm_num) ≤ 1 / 2 ∧
    1 - 1 / ((2 * 2 : ℕ) : ℝ) ≤ chargedInitialSuccess toyTable (2 * chargedBudget 4) := by
  refine ⟨(Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_single_longer_run_comparison toyTable (by norm_num) 2 (by norm_num)).1, ?_, ?_⟩
  · exact (Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_single_longer_run_comparison toyTable (by norm_num) 2 (by norm_num)).2.1
  · exact (Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_single_longer_run_comparison toyTable (by norm_num) 2 (by norm_num)).2.2.1

/-- **The two source bounds coincide exactly for `c ≤ 2`.**  The independent
repetition bound and the single-longer-run bound are the same number for one
and for two runs, and the repetition bound is strictly stronger from three runs
on. -/
theorem toy_single_longer_run_bounds_crossover :
    (1 - 1 / ((2 * 1 : ℕ) : ℝ) = 1 - (1 / 2 : ℝ) ^ 1) ∧
    (1 - 1 / ((2 * 2 : ℕ) : ℝ) = 1 - (1 / 2 : ℝ) ^ 2) ∧
    ¬ (1 - 1 / ((2 * 3 : ℕ) : ℝ) = 1 - (1 / 2 : ℝ) ^ 3) := by
  have h12 := (Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_single_longer_run_comparison toyTable (by norm_num) 2 (by norm_num)).2.2.2
  have h3 := (Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_single_longer_run_comparison toyTable (by norm_num) 3 (by norm_num)).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · exact h12.mpr (by norm_num)
  · exact fun h => by have := h3.mp h; omega

/-- **The exact comparison direction on the actual probabilities.**  The `c`
independent runs are at least as good as the single longer run exactly when the
actual failure `f` satisfies `f^c ≥ 1/(2c)`. -/
theorem toy_actual_comparison_direction :
    (1 - independentRunsFailure toyTable (by norm_num) 3
        ≤ 1 - 1 / ((2 * 3 : ℕ) : ℝ)) ↔
      (1 / ((2 * 3 : ℕ) : ℝ) ≤ (singleRunFailure toyTable (by norm_num)) ^ 3) :=
  Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_actual_comparison_direction toyTable (by norm_num) 3 (by norm_num)

/-- **The source's own bounds do not decide the comparison from `c = 3` on.**
With the largest failure the source's bounds allow, the independent-repetition
bound is strictly the stronger one. -/
theorem toy_no_unconditional_direction_for_large_c :
    (1 / 2 : ℝ) ^ 3 < 1 / ((2 * 3 : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) ^ 4 < 1 / ((2 * 4 : ℕ) : ℝ) := by
  refine ⟨Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_no_unconditional_direction_for_large_c toyTable (by norm_num) 3 (by norm_num),
    Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_no_unconditional_direction_for_large_c toyTable (by norm_num) 4 (by norm_num)⟩

/-- **The decision criterion: the source's bounds decide exactly for `c ≤ 2`,
and for `c ≥ 3` they straddle the largest admissible failure.** -/
theorem toy_comparison_decision_criterion :
    (1 - 1 / ((2 * 2 : ℕ) : ℝ) = 1 - (1 / 2 : ℝ) ^ 2 ↔ 2 ≤ 2) ∧
      ((1 / 2 : ℝ) ^ 3 < 1 / ((2 * 3 : ℕ) : ℝ) ↔ 3 ≤ 3) :=
  ⟨(Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_comparison_decision_criterion toyTable (by norm_num) 2 (by norm_num)).1,
    (Qatlib.Concepts.AmplitudeSearch.Amplification.clause7_comparison_decision_criterion toyTable (by norm_num) 3 (by norm_num)).2⟩

end QatlibTests.MinimumRuntimeCompletionRegression.Refined
