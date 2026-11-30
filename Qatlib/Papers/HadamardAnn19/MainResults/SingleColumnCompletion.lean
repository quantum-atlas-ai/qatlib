/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completing a single missing Hadamard column

The completion examples of [Suksmono and Minato, *Finding Hadamard matrices
by a quantum annealing machine*, arXiv:1902.07890v3](https://arxiv.org/pdf/1902.07890v3)
include square sign matrices with one missing column. With all other columns
orthogonal, the residual projection has constant diagonal. Its column at
the first row gives a deterministic completion, with first sign fixed to
`+1`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Matrix

namespace Qatlib.Papers.HadamardAnn19.MainResults

noncomputable section

variable {n : ℕ}

/-- The projection onto the complement of the given orthogonal columns. -/
def orthogonalResidual (A : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 - ((n + 1 : ℕ) : ℝ)⁻¹ • (A * Aᵀ)

/-- The candidate missing column, with the first sign chosen positive. -/
def missingColumn (A : Matrix (Fin (n + 1)) (Fin n) ℝ) (i : Fin (n + 1)) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * orthogonalResidual A i 0

/-- Append the given column after all the prescribed columns. -/
def appendColumn (A : Matrix (Fin (n + 1)) (Fin n) ℝ) (v : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i => Fin.snoc (A i) (v i)

private theorem sign_row_sq (A : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (i : Fin (n + 1)) :
    (∑ j, A i j * A i j) = (n : ℝ) := by
  have hterm (j : Fin n) : A i j * A i j = 1 := by
    rcases hA i j with h | h <;> norm_num [h]
  simp [hterm]

private theorem residual_diagonal (A : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (i : Fin (n + 1)) :
    orthogonalResidual A i i = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [orthogonalResidual, Matrix.mul_apply, Matrix.transpose_apply, sign_row_sq A hA, smul_eq_mul]
  field_simp
  ring

private theorem residual_orthogonal (A : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hG : Aᵀ * A = ((n + 1 : ℕ) : ℝ) • 1) : Aᵀ * orthogonalResidual A = 0 := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold orthogonalResidual
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hG, Matrix.smul_mul,
    Matrix.one_mul,
    smul_smul, inv_mul_cancel₀ hn, one_smul, sub_self]

private theorem residual_sq (A : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hG : Aᵀ * A = ((n + 1 : ℕ) : ℝ) • 1) :
    orthogonalResidual A * orthogonalResidual A = orthogonalResidual A := by
  change (1 - ((n + 1 : ℕ) : ℝ)⁻¹ • (A * Aᵀ)) * orthogonalResidual A = _
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, residual_orthogonal A hG,
    Matrix.mul_zero, smul_zero, sub_zero]

private theorem residual_transpose (A : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    (orthogonalResidual A)ᵀ = orthogonalResidual A := by
  simp [orthogonalResidual, Matrix.transpose_mul]

private theorem missingColumn_orthogonal (A : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hG : Aᵀ * A = ((n + 1 : ℕ) : ℝ) • 1) (j : Fin n) :
    (∑ i, A i j * missingColumn A i) = 0 := by
  have h := congrArg (fun B : Matrix (Fin n) (Fin (n + 1)) ℝ => B j 0)
    (residual_orthogonal A hG)
  change (∑ i, A i j * orthogonalResidual A i 0) = 0 at h
  calc
    _ = ((n + 1 : ℕ) : ℝ) * ∑ i, A i j * orthogonalResidual A i 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold missingColumn
      ring
    _ = _ := by rw [h, mul_zero]

private theorem missingColumn_sq (A : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (hG : Aᵀ * A = ((n + 1 : ℕ) : ℝ) • 1) :
    (∑ i, missingColumn A i * missingColumn A i) = ((n + 1 : ℕ) : ℝ) := by
  let P := orthogonalResidual A
  have hsym (i : Fin (n + 1)) : P 0 i = P i 0 :=
    congrArg (fun B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => B i 0) (residual_transpose A)
  have h := congrArg (fun B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => B 0 0) (residual_sq A hG)
  change (∑ i, P 0 i * P i 0) = P 0 0 at h
  simp_rw [hsym] at h
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    _ = (((n + 1 : ℕ) : ℝ) ^ 2) * ∑ i, P i 0 * P i 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold missingColumn P
      ring
    _ = _ := by
      rw [h]
      change (((n + 1 : ℕ) : ℝ) ^ 2) * orthogonalResidual A 0 0 = _
      rw [residual_diagonal A hA]
      field_simp

private theorem appendColumn_gram (A : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (v : Fin (n + 1) → ℝ) (hG : Aᵀ * A = ((n + 1 : ℕ) : ℝ) • 1)
    (hcross : ∀ j, ∑ i, A i j * v i = 0)
    (hv : (∑ i, v i * v i) = ((n + 1 : ℕ) : ℝ)) :
    (appendColumn A v)ᵀ * appendColumn A v = ((n + 1 : ℕ) : ℝ) • 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply, appendColumn, hv, smul_eq_mul]
    · have hc : (∑ r, v r * A r j) = 0 := by simpa only [mul_comm] using hcross j
      have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp [Matrix.mul_apply, appendColumn, smul_eq_mul, hc, hne]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply, appendColumn, smul_eq_mul, hcross]
    · have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) hG
      simpa [Matrix.mul_apply, appendColumn, Matrix.one_apply, smul_eq_mul] using h

private theorem row_gram_of_column_gram (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hB : Bᵀ * B = ((n + 1 : ℕ) : ℝ) • 1) : B * Bᵀ = ((n + 1 : ℕ) : ℝ) • 1 := by
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hleft : (((n + 1 : ℕ) : ℝ)⁻¹ • Bᵀ) * B = 1 := by
    rw [Matrix.smul_mul, hB, smul_smul, inv_mul_cancel₀ hm, one_smul]
  have hright := mul_eq_one_comm.mp hleft
  rw [Matrix.mul_smul] at hright
  have h := congrArg (fun C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => ((n + 1 : ℕ) : ℝ) • C) hright
  simpa only [smul_smul, mul_inv_cancel₀ hm, one_smul] using h

/-- Any sign matrix with one missing column and orthogonal prescribed
columns completes to a Hadamard matrix. The given formula fixes its first
new entry at `+1` and leaves the prescribed columns in order. -/
theorem complete_single_hadamard_column (A : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1) (hG : Aᵀ * A = ((n + 1 : ℕ) : ℝ) • 1) :
    missingColumn A 0 = 1 ∧ (∀ i, missingColumn A i = 1 ∨ missingColumn A i = -1) ∧
      (appendColumn A (missingColumn A))ᵀ * appendColumn A (missingColumn A) =
        ((n + 1 : ℕ) : ℝ) • 1 := by
  have hcol := appendColumn_gram A (missingColumn A) hG
    (missingColumn_orthogonal A hG) (missingColumn_sq A hA hG)
  have hrow := row_gram_of_column_gram _ hcol
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, hcol⟩
  · rw [missingColumn, residual_diagonal A hA, mul_inv_cancel₀ hm]
  · intro i
    have h := congrArg (fun B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => B i i) hrow
    change (∑ j, appendColumn A (missingColumn A) i j *
      appendColumn A (missingColumn A) i j) = (((n + 1 : ℕ) : ℝ) • 1 :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i i at h
    rw [Fin.sum_univ_castSucc] at h
    simp [appendColumn, sign_row_sq A hA, smul_eq_mul] at h
    have hfactor : (missingColumn A i - 1) * (missingColumn A i + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with ha | ha
    · exact Or.inl (sub_eq_zero.mp ha)
    · exact Or.inr (eq_neg_of_add_eq_zero_left ha)

end
end Qatlib.Papers.HadamardAnn19.MainResults
