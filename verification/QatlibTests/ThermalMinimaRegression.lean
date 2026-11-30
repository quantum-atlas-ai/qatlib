/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumMinima23.ThermalDescent
import Mathlib.Tactic.NormNum

set_option warningAsError true

namespace QatlibTests.ThermalMinimaRegression

open Qatlib.Papers.QuantumMinima23.ThermalDescent
open Qatlib.Concepts.ThermalGradient.LocalVariation
open Qatlib.Foundations.PureStateMath

/-- The finite evolution API exposes the unperturbed state to an ordinary consumer. -/
theorem thermal_zero {d m : Nat} (system : ThermalSystem d m) (ρ : Operator d) :
    system.evolve 0 ρ = ρ := system.evolve_zero ρ

/-- The stopping threshold leaves slack for the absolute estimation error. -/
theorem stop_has_margin {estimate actual : ℝ} (error : |estimate - actual| < 99 / 10000)
    (stopped : -(99 / 100 : ℝ) ≤ estimate) : -1 < actual := by
  apply stopping_gradient (ε := 1) (by norm_num)
  · simpa using error
  · simpa using stopped

end QatlibTests.ThermalMinimaRegression
