/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.DigitDissip21.Tolerance
import Mathlib.Tactic.NormNum

/-!
# Digital thermalization regression

A two-level Gibbs bath meets the system through a swap. The test starts
with a state concentrated in the lower energy level and checks the exact
Gibbs output and the detailed-balance certificate. It also checks the
three-sweep perturbation weight for contraction factor one half.
-/

namespace QatlibTests.DigitalDissipRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GibbsMetropolis.RationalBath
open Qatlib.Concepts.QuantumGibbs.DetailedBalance
open Qatlib.Papers.DigitDissip21

private def energy (i : Fin 2) : ℝ := i.val

private noncomputable def lowerLevel : Operator 2 :=
  Matrix.diagonal fun i => if i = 0 then 1 else 0

private theorem lower_level_trace : Matrix.trace lowerLevel = 1 := by
  norm_num [lowerLevel, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- The digital swap sends the lower-basis state to the finite-temperature Gibbs density. -/
example :
    (thermalSwapCycle (by decide : 0 < 2) energy 1).map lowerLevel =
      diagonalGibbsDensity 2 (by decide) energy 1 := by
  rw [thermal_swap_cycle_apply, lower_level_trace, one_smul]

/-- The implementation also furnishes a quantum detailed-balance certificate. -/
example :
    QuantumDetailedBalance (thermalSwapCycle (by decide : 0 < 2) energy 1).map
      (diagonalGibbsDensity 2 (by decide) energy 1) :=
  thermal_swap_cycle_detailed_balance (by decide) energy 1

/-- Three sweeps with contraction factor one half yield a perturbation multiplier of seven fourths. -/
example : geometricWeight (1 / 2) 3 = 7 / 4 := by norm_num [geometricWeight]

end QatlibTests.DigitalDissipRegression
