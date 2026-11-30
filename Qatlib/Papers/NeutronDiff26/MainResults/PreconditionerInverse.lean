/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# BPX inverse identity

The finest-level block in the BPX matrix is the identity. This gives a
right inverse for the rectangular matrix of prolongations, which suffices
to recover the inverse stiffness matrix from the first Penrose equation.
This is the algebraic step of [arXiv:2604.05098v2](https://arxiv.org/abs/2604.05098v2),
Theorem 9, Eq. (124). The construction of the multilevel interpolation
operators and the block-encoding cost are outside this module.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.NeutronDiff26.MainResults

open Matrix

/-- Compressing an inner inverse of the lifted stiffness matrix recovers the
ordinary inverse whenever the prolongation matrix has a right inverse.
Every Moore–Penrose pseudoinverse satisfies the required inner-inverse equation. -/
theorem compress_inner_inverse_eq_inverse {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (L : Matrix n n ℝ) (F : Matrix n m ℝ) (S : Matrix m n ℝ)
    (P : Matrix m m ℝ) (hL : IsUnit L.det) (hS : F * S = 1)
    (hP : (Fᵀ * L * F) * P * (Fᵀ * L * F) = Fᵀ * L * F) :
    F * P * Fᵀ = L⁻¹ := by
  have hST : Sᵀ * Fᵀ = 1 := by
    rw [← transpose_mul, hS, transpose_one]
  have cancelLeft (X : Matrix n n ℝ) : Sᵀ * (Fᵀ * X) = X := by
    rw [← Matrix.mul_assoc, hST, Matrix.one_mul]
  have cancelRight : L * (F * S) = L := by rw [hS, Matrix.mul_one]
  have h : L * (F * (P * (Fᵀ * L))) = L := by
    have compressed := congrArg (fun A : Matrix m m ℝ => Sᵀ * (A * S)) hP
    simpa only [Matrix.mul_assoc, cancelLeft, cancelRight] using compressed
  have h' := congrArg (fun A : Matrix n n ℝ => L⁻¹ * A * L⁻¹) h
  simpa only [← Matrix.mul_assoc, nonsing_inv_mul L hL, Matrix.one_mul,
    mul_nonsing_inv_cancel_right L _ hL] using h'

/-- Appending the finest-level identity to any coarse prolongation blocks
gives the BPX inverse identity for every inner inverse of the lifted matrix. -/
theorem bpx_inverse_of_finest_identity {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (L : Matrix n n ℝ) (coarse : Matrix n m ℝ)
    (P : Matrix (m ⊕ n) (m ⊕ n) ℝ) (hL : IsUnit L.det)
    (hP : let F := fromCols coarse (1 : Matrix n n ℝ)
      (Fᵀ * L * F) * P * (Fᵀ * L * F) = Fᵀ * L * F) :
    let F := fromCols coarse (1 : Matrix n n ℝ)
    F * P * Fᵀ = L⁻¹ := by
  dsimp only at hP ⊢
  apply compress_inner_inverse_eq_inverse L _ (fromRows (0 : Matrix m n ℝ) 1) P hL
  · rw [fromCols_mul_fromRows, Matrix.mul_zero, Matrix.one_mul, zero_add]
  · exact hP

end Qatlib.Papers.NeutronDiff26.MainResults
