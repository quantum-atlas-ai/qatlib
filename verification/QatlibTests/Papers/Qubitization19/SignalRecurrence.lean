/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Qubitization19.MainResults.SignalRecurrence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Strict consumer for the iterate of a swap and a nontrivial signal projection. -/

set_option warningAsError true
open scoped Matrix
open Qatlib.Papers.Qubitization19.MainResults

namespace QatlibTests.Papers.Qubitization19.SignalRecurrence

private def projection : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then 1 else 0)

private def oracle : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1

example :
    ((projection + projection - 1) * oracle) *
      ((projection + projection - 1) * oracle) * projection = -projection := by
  have hp : projection * projection = projection := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have hps : projectionᴴ = projection := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projection, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  have hu : oracleᴴ * oracle = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [oracle, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply]
  have hs : projection * oracle * projection = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projection, oracle, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have hunit : oracle * oracle = 1 := by
    have hself : oracleᴴ = oracle := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [oracle, Matrix.conjTranspose_apply]
    simpa only [hself] using hu
  obtain ⟨_, h⟩ := (qubitization_corners_iff_signal_recurrence projection oracle 0 hp hps hu).mp
    ⟨hs, by rw [hunit, mul_one, hp]⟩
  simpa using h

end QatlibTests.Papers.Qubitization19.SignalRecurrence
