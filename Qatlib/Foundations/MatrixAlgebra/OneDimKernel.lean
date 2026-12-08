/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Block

/-!
# Commutation of symmetric matrices with a scalar border

Over a commutative ring, a transpose-symmetric matrix on `r ⊕ Unit` has
a symmetric support block, a column coupling, and a scalar corner. Two
such matrices commute exactly when their support and coupling blocks
satisfy the two equations in the theorem below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Matrix

namespace Qatlib.Foundations.MatrixAlgebra.OneDimKernel

variable {R : Type*} [CommRing R] {r : Type*} [Fintype r]

/-- The scalar block carried by a one-dimensional kernel. -/
def k1Scalar (a : R) : Matrix Unit Unit R :=
  Matrix.of fun _ _ => a

/-- A transpose-symmetric block representative with support block `A`, coupling `y`,
and one-dimensional kernel scalar `a`. -/
def k1Block (A : Matrix r r R) (y : Matrix r Unit R) (a : R) :
    Matrix (r ⊕ Unit) (r ⊕ Unit) R :=
  Matrix.fromBlocks A y yᵀ (k1Scalar a)

omit [Fintype r] in
/-- Right multiplication by the one-entry scalar block scales a column. -/
theorem k1Vec_mul_scalar (y : Matrix r Unit R) (a : R) :
    y * k1Scalar a = a • y := by
  ext i j
  cases j
  simp [Matrix.mul_apply, k1Scalar, Finset.univ_unique, mul_comm]

omit [Fintype r] in
/-- Left multiplication by the one-entry scalar block scales a row. -/
theorem k1Scalar_mul_vec (y : Matrix Unit r R) (a : R) :
    k1Scalar a * y = a • y := by
  ext i j
  cases i
  simp [Matrix.mul_apply, k1Scalar, Finset.univ_unique]

/-- For symmetric support blocks, commutation of two one-dimensional-kernel
block representatives is exactly the support equation and the coupling
equation encoded by the displayed kernel scalars. -/
theorem k1Block_commute_iff
    (A1 A2 : Matrix r r R) (y1 y2 : Matrix r Unit R) (a1 a2 : R)
    (hA1 : A1ᵀ = A1) (hA2 : A2ᵀ = A2) :
    k1Block A1 y1 a1 * k1Block A2 y2 a2
      = k1Block A2 y2 a2 * k1Block A1 y1 a1 ↔
    A1 * A2 + y1 * y2ᵀ = A2 * A1 + y2 * y1ᵀ ∧
      A1 * y2 + a2 • y1 = A2 * y1 + a1 • y2 := by
  constructor
  · intro h
    have h11 := congrArg Matrix.toBlocks₁₁ h
    have h12 := congrArg Matrix.toBlocks₁₂ h
    simp [k1Block, Matrix.fromBlocks_multiply, k1Vec_mul_scalar] at h11 h12
    exact ⟨h11, h12⟩
  · rintro ⟨h11, h12⟩
    have h21 := congrArg Matrix.transpose h12
    simp [Matrix.transpose_mul, Matrix.transpose_smul, hA1, hA2] at h21
    unfold k1Block
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    apply Matrix.ext_iff_blocks.mpr
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
    refine ⟨h11, ?_, ?_, ?_⟩
    · rw [k1Vec_mul_scalar y1 a2, k1Vec_mul_scalar y2 a1]
      exact h12
    · rw [k1Scalar_mul_vec (y2ᵀ) a1, k1Scalar_mul_vec (y1ᵀ) a2]
      exact h21.symm
    · ext i j
      cases i; cases j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, k1Scalar,
        Finset.univ_unique]
      have hcomm : ∑ k, y1ᵀ PUnit.unit k * y2 k PUnit.unit
          = ∑ k, y2ᵀ PUnit.unit k * y1 k PUnit.unit :=
        Finset.sum_congr (rfl : (Finset.univ : Finset r) = Finset.univ) fun k _ => by
          simp only [Matrix.transpose_apply]
          exact mul_comm _ _
      rw [hcomm]
      congr 1
      simp [mul_comm]

end Qatlib.Foundations.MatrixAlgebra.OneDimKernel
