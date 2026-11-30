/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NoisyNonlin25.MainResults.CubicCommutatorCoefficients
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

set_option warningAsError true
set_option autoImplicit false

open Qatlib.Papers.NoisyNonlin25.MainResults

private noncomputable def rates (i : Fin 3) : ℝ :=
  if i = 0 then 1 else if i = 1 then 4 else 9

private noncomputable def coefficients (i j k : Fin 3) : ℝ :=
  if (i, j, k) = (0, 1, 2) then 1 else if (i, j, k) = (1, 2, 0) then 2
  else if (i, j, k) = (2, 0, 1) then -1 else 0

private theorem coeffBound (i j k : Fin 3) : |coefficients i j k| ≤ 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [coefficients]

private theorem lowestRate (i : Fin 3) : rates 0 ≤ rates i := by
  fin_cases i <;> norm_num [rates]

private theorem balance :
    rates 0 * coefficients 0 1 2 + rates 1 * coefficients 1 2 0 +
      rates 2 * coefficients 2 0 1 = 0 := by
  norm_num [rates, coefficients]

example :
    |coefficients 0 1 2| * Real.sqrt (rates 0) * (Real.sqrt (rates 1 * rates 2))⁻¹ *
      |rates 1 + rates 2 - rates 0| ≤ 4 * 2 * (rates 0)⁻¹ * Real.sqrt (rates 0 * rates 1 * rates 2) :=
  proposition3_cubic_commutator_bound rates coefficients (by norm_num)
    (by norm_num [rates]) lowestRate coeffBound 0 1 2 balance

example :
    |coefficients 0 1 2| * Real.sqrt (rates 0) * (Real.sqrt (rates 1 * rates 2))⁻¹ *
      |rates 1 + rates 2 - rates 0| = 2 := by
  norm_num [rates, coefficients]
