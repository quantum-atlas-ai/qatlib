/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fintype.Prod

/-! # Repetition, pulse-time and uncertainty budgets of the trapped-ion experiment

[XiongIonInfo2018], Figs. 2–3 and Tables II and IV, reports 40,000 repetitions per
data point. The times below count the stated operations, exclusive of cooling and readout.
The error entries are the parenthesized standard errors of the exponential averages,
in thousandths. They are distinct from deviations of the central values from one.
-/

@[expose] public section

namespace Qatlib.Papers.IonInfoFt18.ExperimentBudget

/-- The two initial-state preparation protocols. -/
inductive Preparation where
  | pure | gibbs
  deriving DecidableEq

/-- Active operation time in microseconds for one repetition. -/
def pulseTime : Preparation → Nat
  | .pure => 50
  | .gibbs => 3000

/-- Duration in microseconds for the serial repetitions attached to one data point. -/
def pointTime (kind : Preparation) : Nat := 40000 * pulseTime kind

/-- The active times per data point are 2 s and 120 s, respectively. -/
theorem active_time_per_point :
    pointTime .pure = 2000000 ∧ pointTime .gibbs = 120000000 ∧
      pointTime .gibbs = 60 * pointTime .pure := by decide

/-- Standard errors in Table II in row-major order, in thousandths. -/
def pureErrors : List Nat := [25, 8, 11, 20, 39, 61, 63, 29, 59, 78, 55, 29]

/-- Standard errors in Table IV in row-major order, in thousandths. -/
def gibbsErrors : List Nat := [14, 17, 14, 17, 20, 17, 23, 26, 24]

/-- The largest reported error is exactly 0.078 for pure states and 0.026 for Gibbs
states. In particular all Gibbs entries obey the strict 0.030 bound. -/
theorem reported_error_bounds :
    pureErrors.max? = some 78 ∧ gibbsErrors.max? = some 26 ∧
    (∀ e ∈ pureErrors, e ≤ 78) ∧ (∀ e ∈ gibbsErrors, e < 30) := by decide

end Qatlib.Papers.IonInfoFt18.ExperimentBudget
