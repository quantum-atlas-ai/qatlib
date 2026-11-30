/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QCatalysis20.Approximation.SingleEigenvalueTruncation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Finset
open scoped BigOperators
open Qatlib.Papers.QCatalysis20.Approximation

namespace QatlibTests.CatalysisTruncation

private def weights : Fin 2 → ℝ := ![2, 3]

example : ‖(1 / 2 : ℝ) • ((5 : ℝ) ^ 2 - (3 : ℝ) ^ 2)‖ ≤ 8 := by
  have h := single_eigenvalue_truncation_bound weights (fun _ => (1 : ℝ))
    (by intro i; norm_num) 0
  have hrest : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [hrest, Fin.sum_univ_two] at h
  convert h using 1 <;> norm_num [weights]

example : ‖(1 / 2 : ℝ) • ((-1 : ℝ) + 1)‖ ≤ 1 :=
  norm_spin_average_le_one (-1 : ℝ) 1 (by norm_num) (by norm_num)

end QatlibTests.CatalysisTruncation
