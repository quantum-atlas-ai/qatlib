/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumSVM13.TrainSystem.RidgeSaddleSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Matrix
open Qatlib.Papers.QuantumSVM13.TrainSystem

namespace QatlibTests.QsvmRidgeSaddleSystem

private def labels : Fin 2 → ℝ := ![1, -1]

/-- Two orthogonal training rows with opposite labels admit a unique ridge solution. -/
theorem independent_training_rows :
    ∃! z : ℝ × (Fin 2 → ℝ), ridgeSaddleMap (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 z =
      (0, labels) := by
  simpa using exists_unique_ridge_training (1 : Matrix (Fin 2) (Fin 2) ℝ) labels
    (show (0 : ℝ) < 1 by norm_num)

/-- With unit ridge, the same training data gives zero bias and coefficients one half
of the labels. -/
theorem independent_training_coefficients :
    ridgeSaddleMap (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (0, ![1 / 2, -(1 / 2)]) =
      (0, labels) := by
  apply Prod.ext
  · change (∑ i : Fin 2, ![(1 / 2 : ℝ), -(1 / 2)] i) = 0
    norm_num [Fin.sum_univ_two]
  · funext i
    change 0 + (((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ) • 1) *ᵥ
      ![(1 / 2 : ℝ), -(1 / 2)]) i = labels i
    fin_cases i <;> norm_num [Matrix.add_mulVec, labels]

end QatlibTests.QsvmRidgeSaddleSystem
