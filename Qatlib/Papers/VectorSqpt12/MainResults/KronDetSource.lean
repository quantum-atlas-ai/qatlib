/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum.Basic

@[expose] public section

/-!
# Kronecker determinant in standard process tomography

Wu, arXiv:1212.0105v1, p. 8, uses a Kronecker determinant identity in
Theorem 11. The printed identity omits the dimension exponents. We compare
the printed and actual values on a two-dimensional example, and use the
correct identity to show that the change of coordinates in Eq. (46)
preserves the determinant of the canonical reshuffling.
-/

namespace Qatlib.Papers.VectorSqpt12.MainResults

open scoped Kronecker Matrix
set_option autoImplicit false
set_option warningAsError true

/-- For twice the two-dimensional identity and the identity, the actual and printed
determinants are sixteen and four respectively. -/
theorem printed_tensor_det_counterexample :
    (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 16 ∧
    (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).det *
      (1 : Matrix (Fin 2) (Fin 2) ℂ).det = 4 := by
  norm_num [Matrix.det_kronecker, Matrix.det_smul]

/-- The change of coordinates in Eq. (46) has the same determinant as the
canonical reshuffling: the two preparation determinants and the unitary
determinants cancel after taking the dimension powers. -/
theorem sqpt_coord_det {I : Type*} [Fintype I] [DecidableEq I]
    (P Pinv U : Matrix I I ℂ) (W : Matrix (I × I) (I × I) ℂ)
    (hP : Pinv * P = 1) (hU : Uᴴ * U = 1) :
    ((Pinv ⊗ₖ Pᵀ) * W * (U ⊗ₖ (Uᴴ)ᵀ)).det = W.det := by
  have hPdet : Pinv.det * P.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hP
  have hUdet : U.det * star U.det = 1 := by
    have h := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
    rwa [mul_comm]
  calc
    ((Pinv ⊗ₖ Pᵀ) * W * (U ⊗ₖ (Uᴴ)ᵀ)).det =
        (Pinv.det * P.det) ^ Fintype.card I * W.det *
          (U.det * star U.det) ^ Fintype.card I := by
      simp only [Matrix.det_mul, Matrix.det_kronecker, Matrix.det_transpose,
        Matrix.det_conjTranspose, mul_pow]
    _ = W.det := by rw [hPdet, hUdet, one_pow, one_mul, mul_one]

/-- The corrected determinant argument yields a unique process-coordinate vector
for every observation vector in Eq. (47). The reshuffling satisfies Eq. (21). -/
theorem sqpt_coords_unique {I : Type*} [Fintype I] [DecidableEq I]
    (P Pinv U : Matrix I I ℂ) (W : Matrix (I × I) (I × I) ℂ)
    (hP : Pinv * P = 1) (hU : Uᴴ * U = 1) (hW : W * W = 1)
    (observed : I × I → ℂ) :
    ∃! coords : I × I → ℂ, ((Pinv ⊗ₖ Pᵀ) * W * (U ⊗ₖ (Uᴴ)ᵀ)).mulVec coords = observed := by
  let B := (Pinv ⊗ₖ Pᵀ) * W * (U ⊗ₖ (Uᴴ)ᵀ)
  have hBdet : IsUnit B.det := by
    rw [show B.det = W.det from sqpt_coord_det P Pinv U W hP hU]
    exact Matrix.isUnit_det_of_left_inverse hW
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 hBdet
  exact Function.Bijective.existsUnique
    ⟨Matrix.mulVec_injective_iff_isUnit.2 hB, Matrix.mulVec_surjective_iff_isUnit.2 hB⟩ observed

end Qatlib.Papers.VectorSqpt12.MainResults
