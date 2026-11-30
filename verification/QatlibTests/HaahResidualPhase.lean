/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSPHaah19.Theory.ResidualPhase
import Mathlib.Tactic.FinCases

set_option warningAsError true

open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QSPHaah19

private noncomputable def phase : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I, -Complex.I]

example : ‖phase - 1‖ ^ 2 = 2 := by
  have hunit : phase.conjTranspose * phase = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phase, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  have hdet : phase.det = 1 := by
    simp [phase, Complex.I_mul_I]
  have h := residualPhase_of_antiReciprocal (fun _ => phase) phase []
    (by intro t; simp) (by intro t; simp [phase]) (by intro t; simp [phase]) hunit hdet
  simpa [phase] using h.2.2.2
