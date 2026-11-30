/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LowEnergyProd24.RetainedBound.StepBudget

/-! Strict ordinary-module consumer for the low-energy step selector. -/

open Qatlib.Papers.LowEnergyProd24

set_option warningAsError true in
example (p : ℕ) (hp : 0 < p) (A T ε : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T) (hε : 0 < ε) :
    let r := retainedSteps p A T ε
    (r : ℝ) * (A * (T / (r : ℝ)) ^ (p + 1) / (p + 1) + ε / (2 * r)) ≤ ε :=
  retainedSteps_budget p hp A T ε hA hT hε
