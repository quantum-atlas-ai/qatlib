/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Antiderivative
public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exact means for thirteen queries and the distinction from pointwise order

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
namespace Partial
variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Interval

/-- Integrate the polynomial in the unmarked fraction. -/
def primitive13 (x : ℝ) := areaLow x+areaMiddle x+areaHigh x

/-- Differentiate the combined primitive to recover the full failure polynomial. -/
theorem derivative13 (x : ℝ) : HasDerivAt primitive13 (loss 13 x) x := by
  convert ((derivativeLow x).add (derivativeMiddle x)).add (derivativeHigh x) using 1
  · rfl
  rw [loss13,amplitude13,partLow,partMiddle,partHigh]
  ring

/-- Mean failure of partial diffusion at thirteen queries, using exactly
the density four in Section 5. -/
theorem partial_mean :
    (4:ℝ)*(∫ f in (3/4:ℝ)..1, loss 13 (1-f)) =
      54051458508126637/414595635845529600 := by
  have hc : Continuous (loss 13) := by
    rw [show loss 13 = fun z => z*(amplitude13 z)^2 from funext loss13]
    unfold amplitude13
    fun_prop
  rw [intervalIntegral.integral_comp_sub_left (loss 13) 1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => derivative13 x) (hc.intervalIntegrable _ _)]
  norm_num [primitive13,areaLow,areaMiddle,areaHigh]

/-- The fixed-point word at depth three uses thirteen calls. Its exponent
is twenty-seven, giving a different uniform mean from the other algorithm. -/
theorem phase_mean :
    (4:ℝ)*(∫ f in (3/4:ℝ)..1, (1-f)^27) = 1/504403158265495552 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^27) 1,integral_pow]
  norm_num

/-- The average strongly favors the phase scheme, although the exact
finite crossing above rules out a universal pointwise comparison. -/
theorem mean_advantage :
    10^16*(4*(∫ f in (3/4:ℝ)..1, (1-f)^27)) <
      4*(∫ f in (3/4:ℝ)..1, loss 13 (1-f)) := by
  rw [phase_mean,partial_mean]
  norm_num

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
