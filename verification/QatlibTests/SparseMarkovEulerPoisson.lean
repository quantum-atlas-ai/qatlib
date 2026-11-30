/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SparseMarkov16.MainResults.EulerDilation
import Qatlib.Papers.SparseMarkov16.MainResults.PoissonTail
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single-jump dilation and Poisson tail consumer tests

The Pauli X jump exchanges two distinct states and has a nonzero Gram defect
at step size `1/2`. The Poisson bound is tested at its smallest cutoff `7`
and at cutoff `13`.
-/

set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.SparseMarkov16.MainResults.Model
open Qatlib.Papers.SparseMarkov16.MainResults.EulerDilation
open Qatlib.Papers.SparseMarkov16.MainResults.PoissonTail

/-- The Pauli X jump exchanges the two computational basis states. -/
private noncomputable def bitFlip : Op 2 := !![0, 1; 1, 0]

/-- The two-state jump has unit Gram matrix. -/
private theorem bit_flip_gram : bitFlipᴴ * bitFlip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bitFlip, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli X jump has spectral norm one. -/
private theorem norm_bit_flip : ‖bitFlip‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self bitFlip
  rw [bit_flip_gram,
    Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_one_eq] at h
  nlinarith [norm_nonneg bitFlip]

example : ‖(eulerDilation (1 / 2) bitFlip)ᴴ * eulerDilation (1 / 2) bitFlip - 1‖ = 1 / 16 := by
  rw [euler_gram_defect_norm (by norm_num), norm_bit_flip]
  norm_num

example : (offDiagonalDilation (1 / 2) bitFlip)ᴴ * offDiagonalDilation (1 / 2) bitFlip - 1 =
    (1 / 2 : ℂ) • (1 : Op 2) := by
  rw [off_diagonal_dilation_gram_defect (by norm_num)]
  simp [offDiagonalCorrection, gramCorrection, bit_flip_gram]

example : eulerReduced (1 / 2) bitFlip (Matrix.single 1 1 1) -
    eulerStep (1 / 2) bitFlip (Matrix.single 1 1 1) =
      (1 / 16 : ℂ) • (Matrix.single 1 1 1 : Op 2) := by
  rw [euler_reduced_sub_step (by norm_num)]
  simp [gramCorrection, bit_flip_gram, Matrix.conjTranspose_smul]
  norm_num

example : DiamondClose (1 / 16) (eulerReduced (1 / 2) bitFlip) (eulerStep (1 / 2) bitFlip) := by
  convert euler_reduced_diamond_close (ε := 1 / 2) (by norm_num) bitFlip using 1
  norm_num [norm_bit_flip]

example : lowerTail 7 14 ≤ 1 / 64 := by
  rw [show (14 : ℝ) = 2 * ((7 : ℕ) : ℝ) by norm_num]
  exact lower_tail_twice_le_one_div_sixtyfour (N := 7) (by norm_num)

example : lowerTail 13 26 ≤ 1 / 64 := by
  rw [show (26 : ℝ) = 2 * ((13 : ℕ) : ℝ) by norm_num]
  exact lower_tail_twice_le_one_div_sixtyfour (N := 13) (by norm_num)

example : ‖(eulerDilation (1 / 2) bitFlip)ᴴ * eulerDilation (1 / 2) bitFlip - 1‖ ≤ 1 / 16 := by
  have hs : EntryDSparse 1 bitFlip := by
    constructor
    · intro i
      refine ⟨{1 - i}, by simp, ?_⟩
      intro j hj
      fin_cases i <;> fin_cases j <;> simp_all [bitFlip]
    · intro j
      refine ⟨{1 - j}, by simp, ?_⟩
      intro i hi
      fin_cases i <;> fin_cases j <;> simp_all [bitFlip]
  have hb : ∀ i j, ‖bitFlip i j‖ ≤ (1 : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [bitFlip]
  have h := (sparse_euler_dilation_bounds (ε := 1 / 2) (by norm_num) (by norm_num)
    bitFlip hs hb).1
  norm_num at h
  exact h

#print axioms off_diagonal_dilation_gram_defect
#print axioms euler_gram_defect_norm
#print axioms euler_reduced_sub_step
#print axioms euler_reduced_diamond_close
#print axioms sparse_euler_dilation_bounds
#print axioms lower_tail_twice_le_one_div_sixtyfour
