/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FastFwdDissip24.MainResults.BlockOperatorNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Strict consumer for the block norm bound

The upper-triangular operator has a nonzero off-diagonal block and unequal
row and column norms. The first output coordinate sees both input blocks.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QatlibTests.BlockOperatorNormRegression

open Qatlib.Papers.FastFwdDissip24

/-- The scalar entries of the triangular block operator. -/
private noncomputable def coeff (i j : Fin 2) : ℝ :=
  if i = j then 1 else if i = 0 then 2 else 0

/-- Each scalar entry acts by multiplication on its one-dimensional block. -/
private noncomputable def blocks (i j : Fin 2) : ℝ →L[ℝ] ℝ :=
  coeff i j • ContinuousLinearMap.id ℝ ℝ

/-- The norm of a scalar block is its absolute coefficient. -/
private theorem norm_blocks (i j : Fin 2) : ‖blocks i j‖ = |coeff i j| := by
  rw [blocks, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

example :
    blockOperator blocks (WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ))) 0 = 3 := by
  rw [block_operator_apply]
  norm_num [blocks, coeff, Fin.sum_univ_succ]

example : ‖blockOperator blocks‖ ≤ 3 := by
  have hrow (i : Fin 2) : ∑ j, ‖blocks i j‖ ≤ 3 := by
    fin_cases i <;> norm_num [norm_blocks, coeff, Fin.sum_univ_succ]
  have hcol (j : Fin 2) : ∑ i, ‖blocks i j‖ ≤ 3 := by
    fin_cases j <;> norm_num [norm_blocks, coeff, Fin.sum_univ_succ]
  have h := block_operator_norm_le blocks (by norm_num) (by norm_num) hrow hcol
  have hs : Real.sqrt (3 * 3) = 3 := Real.sqrt_mul_self (by norm_num)
  rw [hs] at h
  exact h

end QatlibTests.BlockOperatorNormRegression
