/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CommuteTest05.ChainHitting.KilledBlockGap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option autoImplicit false
open scoped BigOperators Matrix
open Matrix
open Qatlib.Papers.CommuteTest05.ChainHitting

private noncomputable def uniformChain : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2

private theorem uniformChain_rows : ∀ i, ∑ j, uniformChain i j = 1 := by
  intro i
  norm_num [uniformChain, Fin.sum_univ_two]

private theorem uniformChain_gap (y : Fin 2 → ℝ) (hy : (∑ i, y i) = 0) :
    |y ⬝ᵥ (uniformChain *ᵥ y)| ≤ (1 - (1 : ℝ)) * (y ⬝ᵥ y) := by
  have hzero : uniformChain *ᵥ y = 0 := by
    ext i
    change (∑ j, (1 / 2 : ℝ) * y j) = 0
    rw [← Finset.mul_sum, hy, mul_zero]
  rw [hzero, dotProduct_zero, abs_zero, sub_self, zero_mul]

example : ‖euclideanOperator (killedBlock uniformChain ({0} : Finset (Fin 2)))‖ ≤ 1 / 2 := by
  have h := killed_block_opNorm_le uniformChain {0} (show uniformChain.IsSymm from rfl)
    uniformChain_rows (δ := 1) (by norm_num) (by norm_num) uniformChain_gap
  norm_num [markedFraction] at h
  exact h

example : ‖euclideanOperator (killedBlock uniformChain ({0} : Finset (Fin 2)))‖ ≤ 3 / 4 := by
  have hmark : (1 / 2 : ℝ) ≤ markedFraction ({0} : Finset (Fin 2)) := by
    norm_num [markedFraction]
  have h := lemma8_killed_block_opNorm_le uniformChain {0} (show uniformChain.IsSymm from rfl)
    uniformChain_rows (δ := 1) (by norm_num) (by norm_num) (by norm_num) hmark uniformChain_gap
  norm_num at h
  exact h
