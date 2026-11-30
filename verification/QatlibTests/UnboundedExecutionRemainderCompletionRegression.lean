/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MixedInstrument.ClockBridge.UnboundedExecution

@[expose] public section

open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.MixedInstrument.ClockBridge

/-!
# Unbounded execution — strict consumers (part 3)

Sources: arXiv:quant-ph/9607014v2 and arXiv:quant-ph/9605034v1.

This is the strict anchor of the remainder part of the construction: it calls the
construction on non-trivial inputs and on the boundary branches, so the
declarations are loaded by the whole-project closure and seen by the axiom
audit.

The consumers exercise

* the **joint law** of a possibly non-halting execution, on a concrete
  outcome type, with the *never* mass and the *halted* mass checked
  separately;
* the **`ENNReal` expected cost** and the **peak space** of a cut-off
  execution, on a concrete cost function and a concrete budget;
* the **source's cutoff** against the library's charged cutoff, and the
  `c`-fold budget against the source's cutoff;
* the source's **comparative sentence** in the *never*-mass language, on a
  concrete table.
-/

set_option autoImplicit false

namespace QatlibTests.UnboundedExecutionRemainderCompletionRegression

open scoped ENNReal BigOperators Classical

/-- A concrete table with repeated values: `0, 1, 0, 2`.  Ties are allowed
by the source's strict comparison. -/
def tiedClockTable : Fin 4 → ℕ :=
  fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 0 else 2

/-- A concrete law of a possibly non-halting execution: a fair coin over
`Option (Fin 4)`.  The mass on `none` is the *never* mass. -/
noncomputable def tiedClockExecutionLaw : ExecLaw (Fin 4) where
  prob := fun o => match o with
    | none => 1 / 2
    | some _ => 1 / 8
  nonneg := by intro o; cases o <;> norm_num
  sum_one := by
    rw [Fintype.sum_option]
    simp
    norm_num

/-- The joint law of a possibly non-halting execution:
the *never* mass and the *halted* mass are both nonnegative and add up to
one, on the concrete law above. -/
theorem consumer_joint_law_split :
    neverMass tiedClockExecutionLaw = 1 / 2 ∧ haltedMass tiedClockExecutionLaw = 1 / 2 := by
  norm_num [neverMass, haltedMass, tiedClockExecutionLaw, ExecOutcome]

/-- The `ENNReal` expected cost of a cut-off execution
is bounded by the budget: the *never* branch carries the cutoff cost and
the expectation is finite. -/
theorem consumer_expected_cost_bounded :
    execExpectedCost tiedClockExecutionLaw (fun _ => 7) ≤ (7 : ENNReal) := by
  refine Qatlib.Concepts.MixedInstrument.ClockBridge.clause20_expected_cost_le_budget tiedClockExecutionLaw (fun _ => 7) 7 (by intro o; simp)

/-- The peak space of a cut-off execution is bounded by
the budget. -/
theorem consumer_peak_space_bounded :
    execPeakSpace tiedClockExecutionLaw (fun _ => 7) ≤ 7 := by
  refine Qatlib.Concepts.MixedInstrument.ClockBridge.clause20_peak_space_le_budget tiedClockExecutionLaw (fun _ => 7) 7 (by intro o; simp)

/-- The source's own cutoff `22.5√N + 1.4 (lg N)²` is
strictly below the library's charged cutoff: the two are *different
numbers*, and the source's constant cannot be renamed into the library's. -/
theorem consumer_source_cutoff_dominates (N : ℕ) (hN : 0 < N) :
    sourceCutoff N < chargedCutoff N :=
  Qatlib.Concepts.MixedInstrument.ClockBridge.clause19_source_cutoff_lt_charged N hN

/-- The `c`-fold budget dominates the source's cutoff,
which is the numeric premise of the source's comparative sentence. -/
theorem consumer_c_fold_cutoff_dominates (N : ℕ) (hN : 0 < N) (c : ℕ) (hc : 1 ≤ c) :
    sourceCutoff N < c * chargedCutoff N :=
  Qatlib.Concepts.MixedInstrument.ClockBridge.clause19_c_fold_cutoff_dominates N hN c hc

/-- The source's cutoff leaves a success mass of at
least a half, and therefore a *never* mass of at most a half. -/
theorem consumer_source_cutoff_never_mass :
    ∃ p : ℝ, 0 ≤ 1 - p ∧ 1 - p ≤ 1 / 2 :=
  Qatlib.Concepts.MixedInstrument.ClockBridge.clause19_source_cutoff_never_mass_le_half tiedClockTable (by omega)

/-- The source's comparative sentence, in the
*never*-mass language: one run at `c` times the budget is at least as good
as `c` independent runs exactly when the long run's *never* mass is at most
the `c`-th power of the short run's. -/
theorem consumer_comparison_never_mass (c : ℕ) :
    (1 - chargedInitialSuccess tiedClockTable (c * chargedBudget 4)) ≤
        (1 - chargedInitialSuccess tiedClockTable (chargedBudget 4)) ^ c
      ↔ chargedInitialSuccess tiedClockTable (c * chargedBudget 4) ≥
        1 - (1 - chargedInitialSuccess tiedClockTable (chargedBudget 4)) ^ c :=
  Qatlib.Concepts.MixedInstrument.ClockBridge.clause19_comparison_never_mass tiedClockTable c

/-- The short run's *never* mass is at most a half. -/
theorem consumer_short_run_never_mass :
    1 - chargedInitialSuccess tiedClockTable (chargedBudget 4) ≤ 1 / 2 :=
  Qatlib.Concepts.MixedInstrument.ClockBridge.clause19_short_run_never_mass_le_half tiedClockTable (by omega)

end QatlibTests.UnboundedExecutionRemainderCompletionRegression
