/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ImagDBrak24.MainResults.CharacteristicDerivatives
import Mathlib.Tactic.FinCases

/-!
# DB-QITE on a two-level system

The tests use energies zero and two and a normalized state with nonzero weight on
both levels. The unitary-word test uses a basis swap and a positive time step.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Papers.ImagDBrak24.MainResults Qatlib.Papers.ImagDBrak24
open scoped Matrix.Norms.L2Operator BigOperators

namespace QatlibTests.ImagDBrak24StateUpdate

/-- A two-level spectrum with positive gap. -/
private def levels : Fin 2 → ℝ := ![0, 2]

/-- A unit vector with probability weights nine and sixteen over twenty-five. -/
private def sample : Fin 2 → ℂ := ![3 / 5, 4 / 5]

/-- The nontrivial permutation of the two energy levels. -/
private def swapLevels : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The rational amplitudes give exactly unit squared Euclidean norm. -/
private theorem sample_is_state : IsState sample := by
  norm_num [IsState, normSq, sample, Fin.sum_univ_two, Complex.normSq_div]

/-- Swapping the two levels is unitary. -/
private theorem swap_is_unitary : IsUnitary swapLevels := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [swapLevels, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

example : (unitaryEvolve (diagHam levels) 1 *ᵥ sample) 1 =
    Complex.exp (2 * Complex.I) * (4 / 5) := by
  simpa [levels, sample, mul_comm] using diagonal_unitary_evolve_mul_vec levels 1 sample 1

example : dbqiteNext levels (1 / 16) sample =
    sample + ((Complex.exp (↑(Real.sqrt (1 / 16)) * Complex.I) - 1) *
      charFun levels sample (-Real.sqrt (1 / 16))) •
        (unitaryEvolve (diagHam levels) (Real.sqrt (1 / 16)) *ᵥ sample) :=
  dbqite_next_eq_characteristic_update levels _ sample sample_is_state

example : dbqiteUnitaryStep levels sample (1 / 16) swapLevels *ᵥ sample =
    dbqiteNext levels (1 / 16) (swapLevels *ᵥ sample) :=
  dbqite_unitary_step_mul_vec levels sample _ swapLevels swap_is_unitary

example : iteratedDeriv 1 (charFun levels sample) 0 = (32 / 25 : ℂ) * Complex.I := by
  rw [iterated_deriv_char_fun]
  norm_num [Fin.sum_univ_two, levels, sample, weight, Complex.normSq_div]
  ring

example (t : ℝ) : ‖iteratedDeriv 0 (charFun levels sample) t‖ ≤
    ‖diagHam levels ^ 0‖ :=
  norm_iterated_deriv_char_fun_le levels sample sample_is_state 0 t

example (t : ℝ) : ‖iteratedDeriv 4 (charFun levels sample) t‖ ≤
    (16 / 25 : ℝ) * ‖diagHam levels ^ 4‖ := by
  have hf : fidelity (basisVec (0 : Fin 2)) sample = 9 / 25 := by
    norm_num [fidelity, vdot, basisVec, sample, Fin.sum_univ_two, Complex.normSq_div]
  have h := norm_iterated_deriv_char_fun_le_infidelity levels sample sample_is_state 0
    rfl (n := 4) (by decide) t
  rw [hf, show (1 : ℝ) - 9 / 25 = 16 / 25 by norm_num] at h
  exact h

end QatlibTests.ImagDBrak24StateUpdate
