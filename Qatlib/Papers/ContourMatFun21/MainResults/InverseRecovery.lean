/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ContourMatFun21.MainResults.Inverse.InverseExtension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.AncillaErrorLaws
import Mathlib.Algebra.BigOperators.Fin

/-!
# Inverse recovery from the Hermitian extension

[TakahiraEtAl2021Contour], Proposition 11 and Eq. (19)
([arXiv:2106.08076v2](https://arxiv.org/pdf/2106.08076v2#page=12)).
The inverse of the extended matrix places the original inverse in the block
from extension coordinate zero to coordinate one. Selecting those
coordinates gives the compressed inverse and preserves the error bound.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Matrix.Norms.L2Operator BigOperators

namespace Qatlib.Papers.ContourMatFun21.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The inverse of the extension has the given inverse in its lower-left block
and the adjoint of that inverse in its upper-right block. -/
theorem extended_inverse_of_mul_eq_one (A B : Matrix I I ℂ) (hAB : A * B = 1) :
    (extendedMatrix A)⁻¹ = extendedMatrix Bᴴ := by
  have hadj : Aᴴ * Bᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, mul_eq_one_comm.mpr hAB]
    simp
  have hab (i j : I) : (∑ k, A i k * B k j) = if i = j then 1 else 0 := by
    rw [← Matrix.mul_apply, hAB, Matrix.one_apply]
  have hAdj (i j : I) :
      (∑ k, (starRingEnd ℂ) (A k i) * (starRingEnd ℂ) (B j k)) = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix I I ℂ => M i j) hadj
  apply Matrix.inv_eq_right_inv
  ext ⟨i, b⟩ ⟨j, c⟩ : 1
  fin_cases b <;> fin_cases c <;>
    simp [extendedMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      tensorGate_apply, ket01, ket10, Matrix.one_apply, hab, hAdj]

/-- Read the original inverse through the output-one and input-zero coordinates. -/
theorem inverse_lower_left (A : Matrix I I ℂ) (hA : IsUnit A.det) (i j : I) :
    (extendedMatrix A)⁻¹ (i, 1) (j, 0) = A⁻¹ i j := by
  rw [extended_inverse_of_mul_eq_one A A⁻¹ (A.mul_nonsing_inv hA)]
  simp [extendedMatrix, tensorGate_apply, ket01, ket10]

/-- Compressing against two fixed extension coordinates selects the corresponding block. -/
theorem extension_compress_apply (l r : Fin 2)
    (M : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) (i j : I) :
    compress (encodingFiber l) M (encodingFiber r) i j = M (l, i) (r, j) := by
  have hleft (x : Fin 2 × I) :
      (∑ w, (encodingFiber l)ᴴ i w * M w x) = M (l, i) x := by
    simp only [encodingFiber_conjTranspose]
    exact sum_fiber_mul_left (l, i) (fun w => M w x)
  simp only [compress, Matrix.mul_apply, hleft, encodingFiber_apply]
  exact sum_fiber_mul_right (r, j) (fun x => M (l, i) x)

/-- The norm error of the inverse block is at most the norm error of the
extended approximation. The approximation is written with extension first
and can already include the normalization scale of its block encoding. -/
theorem inverse_recovery_error (A : Matrix I I ℂ) (hA : IsUnit A.det)
    (V : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) {ε : ℝ}
    (hV : ‖Matrix.reindex (Equiv.prodComm I (Fin 2)) (Equiv.prodComm I (Fin 2))
        (extendedMatrix A)⁻¹ - V‖ ≤ ε) :
    ‖A⁻¹ - compress (encodingFiber 1) V (encodingFiber 0)‖ ≤ ε := by
  set R := Matrix.reindex (Equiv.prodComm I (Fin 2)) (Equiv.prodComm I (Fin 2))
    (extendedMatrix A)⁻¹ - V with hR
  have heq : compress (encodingFiber 1) R (encodingFiber 0) =
      A⁻¹ - compress (encodingFiber 1) V (encodingFiber 0) := by
    ext i j : 1
    simp [hR, extension_compress_apply, Matrix.reindex_apply, inverse_lower_left A hA]
  have hl : ‖(encodingFiber (I := I) (1 : Fin 2))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le (encodingFiber_isIsometry 1)
  have hr : ‖encodingFiber (I := I) (0 : Fin 2)‖ ≤ 1 :=
    isometry_norm_le (encodingFiber_isIsometry 0)
  rw [← heq, compress]
  calc
    _ ≤ (‖(encodingFiber (I := I) (1 : Fin 2))ᴴ‖ * ‖R‖) *
          ‖encodingFiber (I := I) (0 : Fin 2)‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖R‖ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) hr (norm_nonneg _)
        (mul_nonneg zero_le_one (norm_nonneg _))
    _ ≤ ε := by simpa only [one_mul, mul_one] using hV

end Qatlib.Papers.ContourMatFun21.MainResults
