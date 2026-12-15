/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CosetProjector.FourierSampling

/-!
# Translation of non-Abelian Fourier coefficients

[ChildsVanDam2010], §VI.A, (114), (123) and (125), uses the positive-sign matrix
Fourier transform. In this convention a left translation acts on the row
coordinate, while the right regular action acts by right multiplication with
the inverse representation matrix. The identities hold on every amplitude
vector before a choice of complete irreducible labels.
-/

public section

set_option autoImplicit false
open Qatlib.Concepts.HspRecovery.CosetProjector

namespace Qatlib.Papers.AlgebraicProb08.MainResults

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Under the normalized Fourier block, left translation acts by left multiplication
on the representation row index. -/
theorem fourier_left_regular (D : G →* Matrix ι ι ℂ) (h : G) (ψ : G → ℂ) :
    matrixFourierBlock D (fun x => ψ (h⁻¹ * x)) = D h * matrixFourierBlock D ψ := by
  classical
  rw [matrixFourierBlock, matrixFourierBlock, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro x
  change D h * (ψ x • D x) = ψ (h⁻¹ * (h * x)) • D (h * x)
  rw [inv_mul_cancel_left, map_mul, Matrix.mul_smul]

/-- The right regular action on amplitudes gives right multiplication by the inverse
representation matrix in each Fourier block, as in (125). -/
theorem fourier_right_regular (D : G →* Matrix ι ι ℂ) (h : G) (ψ : G → ℂ) :
    matrixFourierBlock D (fun x => ψ (x * h)) = matrixFourierBlock D ψ * D h⁻¹ := by
  classical
  rw [matrixFourierBlock, matrixFourierBlock, Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.mulRight h⁻¹)
  intro x
  change (ψ x • D x) * D h⁻¹ = ψ (x * h⁻¹ * h) • D (x * h⁻¹)
  rw [inv_mul_cancel_right, map_mul, Matrix.smul_mul]

end Qatlib.Papers.AlgebraicProb08.MainResults
