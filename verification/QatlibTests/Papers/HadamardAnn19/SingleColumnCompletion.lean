/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HadamardAnn19.MainResults.SingleColumnCompletion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Papers.HadamardAnn19.MainResults

private def knownColumn : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ => 1

private theorem knownColumn_gram : knownColumnᵀ * knownColumn = (2 : ℝ) • 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [knownColumn, Matrix.mul_apply, Fin.sum_univ_two]

example : missingColumn knownColumn 0 = 1 ∧
    (appendColumn knownColumn (missingColumn knownColumn))ᵀ *
      appendColumn knownColumn (missingColumn knownColumn) = (2 : ℝ) • 1 := by
  have h := complete_single_hadamard_column knownColumn (fun _ _ => Or.inl rfl)
    (by simpa using knownColumn_gram)
  exact ⟨h.1, by simpa using h.2.2⟩

example : missingColumn knownColumn 1 = -1 := by
  norm_num [missingColumn, orthogonalResidual, knownColumn, Matrix.mul_apply, Matrix.one_apply]
