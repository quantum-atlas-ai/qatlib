/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.SchurComplement.SpectralElimination

@[expose] public section

/-!
# Schur elimination of a row-block Gram matrix

If the retained and eliminated rows of an operator are `X` and `Y`, the
Schur complement of its row Gram matrix is the Gram matrix of `X` restricted
to the true nullspace of `Y`. This formulation retains the Euclidean metric
of the original column space and applies even when the eliminated rows are
linearly dependent.
-/

namespace Qatlib.Foundations.MatrixAlgebra.SchurComplement

open Matrix
open scoped ComplexOrder

variable {𝕜 m n r : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r]

/-- The orthogonal nullspace projector of a finite matrix acting on its column space. -/
noncomputable def rowKernelProjection (Y : Matrix n r 𝕜) : Matrix r r 𝕜 :=
  1 - Yᴴ * spectralPinv (Y * Yᴴ) * Y

/-- The nullspace projector is self-adjoint with respect to the standard Euclidean metric. -/
theorem isHermitian_rowKernelProjection (Y : Matrix n r 𝕜) :
    (rowKernelProjection Y).IsHermitian := by
  exact isHermitian_one.sub (isHermitian_conjTranspose_mul_mul _ (isHermitian_spectralPinv _))

/-- Multiplication by the nullspace projector lands in the kernel of the discarded rows. -/
theorem mul_rowKernelProjection (Y : Matrix n r 𝕜) : Y * rowKernelProjection Y = 0 := by
  let D := Y * Yᴴ
  have hD : D.IsHermitian := isHermitian_mul_conjTranspose_self Y
  have h : (1 - D * spectralPinv D) * (Y * Yᴴ) = 0 := by
    change (1 - D * spectralPinv D) * D = 0
    rw [Matrix.sub_mul, Matrix.one_mul, (spectralPinv_penrose hD).1, sub_self]
  have hY := (mul_self_mul_conjTranspose_eq_zero Y _).mp h
  simpa [rowKernelProjection, D, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] using hY

/-- The nullspace projector kills the image of the adjoint of the discarded row map. -/
theorem rowKernelProjection_mul_adjoint (Y : Matrix n r 𝕜) :
    rowKernelProjection Y * Yᴴ = 0 := by
  simpa only [conjTranspose_mul, (isHermitian_rowKernelProjection Y).eq, conjTranspose_zero]
    using congrArg Matrix.conjTranspose (mul_rowKernelProjection Y)

/-- The orthogonal projector fixes precisely those columns annihilated by the discarded rows. -/
theorem rowKernelProjection_mulVec_eq_self_iff (Y : Matrix n r 𝕜) (v : r → 𝕜) :
    rowKernelProjection Y *ᵥ v = v ↔ Y *ᵥ v = 0 := by
  constructor
  · intro h
    rw [← h, mulVec_mulVec, mul_rowKernelProjection, zero_mulVec]
  · intro h
    simp [rowKernelProjection, sub_mulVec, ← mulVec_mulVec, h]

/-- The orthogonal nullspace projector is idempotent. -/
theorem rowKernelProjection_idempotent (Y : Matrix n r 𝕜) :
    rowKernelProjection Y * rowKernelProjection Y = rowKernelProjection Y := by
  let K := rowKernelProjection Y
  have hK : K = 1 - Yᴴ * spectralPinv (Y * Yᴴ) * Y := rfl
  have hY : Y * K = 0 := mul_rowKernelProjection Y
  change K * K = K
  calc
    K * K = (1 - Yᴴ * spectralPinv (Y * Yᴴ) * Y) * K :=
      congrArg (fun M : Matrix r r 𝕜 => M * K) hK
    _ = K := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hY, Matrix.mul_zero, sub_zero]

/-- The Schur complement of the row Gram matrix is the Gram of the retained rows
projected onto the true kernel of the discarded row map. -/
theorem generalizedSchur_rowGram (X : Matrix m r 𝕜) (Y : Matrix n r 𝕜) :
    generalizedSchur (X * Xᴴ) (X * Yᴴ) (Y * Xᴴ) (Y * Yᴴ) =
      (X * rowKernelProjection Y) * (X * rowKernelProjection Y)ᴴ := by
  rw [conjTranspose_mul, (isHermitian_rowKernelProjection Y).eq,
    Matrix.mul_assoc X, ← Matrix.mul_assoc (rowKernelProjection Y), rowKernelProjection_idempotent]
  simp only [generalizedSchur, rowKernelProjection, Matrix.mul_sub, Matrix.one_mul,
    Matrix.sub_mul, Matrix.mul_assoc]

/-- The eliminated quadratic form equals the squared Euclidean norm of the adjoint
retained-row map followed by the nullspace projection. -/
theorem rowGram_schur_energy_eq_norm_sq [Fintype m]
    (X : Matrix m r 𝕜) (Y : Matrix n r 𝕜) (v : m → 𝕜) :
    RCLike.re (star v ⬝ᵥ
      (generalizedSchur (X * Xᴴ) (X * Yᴴ) (Y * Xᴴ) (Y * Yᴴ) *ᵥ v)) =
      ‖WithLp.toLp 2 ((X * rowKernelProjection Y)ᴴ *ᵥ v)‖ ^ 2 := by
  have hstar : star ((X * rowKernelProjection Y)ᴴ *ᵥ v) =
      star v ᵥ* (X * rowKernelProjection Y) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [generalizedSchur_rowGram, ← mulVec_mulVec, dotProduct_mulVec, ← hstar,
    norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

end Qatlib.Foundations.MatrixAlgebra.SchurComplement
