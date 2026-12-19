/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Polymorphic self-adjoint block dilation (`Q = 0`)

Provides the standard off-diagonal Hermitian block dilation `fromBlocks 0 A Aᴴ 0` on
arbitrary finite or infinite index types `O ⊕ I`, without pulling in linear-solver or QSVT
machinery.

## Main statements

* `hermitianDilation_conjTranspose`, `hermitianDilation_isHermitian`: self-adjointness for
  every rectangular complex matrix `A`.
* `hermitianDilation_mul_self`: square of the dilation as a block-diagonal matrix.
* `hermitianDilation_sq_eq_one`, `hermitianDilation_unitary`: involutive unitary dilation when
  `U * Uᴴ = 1` and `Uᴴ * U = 1`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.OperatorErrors.HermitianDilation

open Matrix
open scoped Matrix

/-- Off-diagonal Hermitian block dilation placing `A` and `Aᴴ` in opposite blocks. -/
def hermitianDilation {O I : Type*} (A : Matrix O I ℂ) : Matrix (O ⊕ I) (O ⊕ I) ℂ :=
  Matrix.fromBlocks 0 A Aᴴ 0

/-- The block dilation is always equal to its own conjugate transpose. -/
@[simp] theorem hermitianDilation_conjTranspose {O I : Type*} (A : Matrix O I ℂ) :
    (hermitianDilation A)ᴴ = hermitianDilation A := by
  simp [hermitianDilation, Matrix.fromBlocks_conjTranspose]

/-- Every rectangular complex matrix has a Hermitian block dilation. -/
theorem hermitianDilation_isHermitian {O I : Type*} (A : Matrix O I ℂ) :
    (hermitianDilation A).IsHermitian :=
  hermitianDilation_conjTranspose A

/-- Squaring the Hermitian block dilation yields the block-diagonal Gram matrix
`diag(A * Aᴴ, Aᴴ * A)`. -/
theorem hermitianDilation_mul_self {O I : Type*} [Fintype O] [Fintype I]
    (A : Matrix O I ℂ) :
    hermitianDilation A * hermitianDilation A =
      Matrix.fromBlocks (A * Aᴴ) 0 0 (Aᴴ * A) := by
  simp [hermitianDilation, Matrix.fromBlocks_multiply]

/-- When `U * Uᴴ = 1` and `Uᴴ * U = 1`, the Hermitian block dilation squares to the identity. -/
theorem hermitianDilation_sq_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hRight : U * Uᴴ = 1) (hLeft : Uᴴ * U = 1) :
    hermitianDilation U * hermitianDilation U = 1 := by
  simp [hermitianDilation, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, hRight, hLeft]

/-- The Hermitian block dilation of any unitary matrix is unitary. -/
theorem hermitianDilation_unitary {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    hermitianDilation U ∈ Matrix.unitaryGroup (I ⊕ I) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hermitianDilation_conjTranspose]
  exact hermitianDilation_sq_eq_one U
    (Matrix.mem_unitaryGroup_iff.mp hU)
    (Matrix.mem_unitaryGroup_iff'.mp hU)

end Qatlib.Foundations.OperatorErrors.HermitianDilation
