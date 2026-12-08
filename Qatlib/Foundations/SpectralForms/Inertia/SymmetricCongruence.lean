/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section

/-!
# Inertia of a real symmetric matrix under congruence

An invertible real congruence from a diagonal matrix preserves the numbers of positive
and negative eigenvalues, counted with multiplicity. The diagonal entries may include zero.
-/

set_option autoImplicit false

open scoped Matrix

namespace Qatlib.Foundations.SpectralForms.Inertia

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A diagonal congruence induces the quadratic isometry given by the transpose of its factor. -/
private theorem equivalent_weighted_sum_squares (L : Matrix n n ℝ) (d : n → ℝ)
    (hL : IsUnit L.det) :
    QuadraticMap.Equivalent (L * Matrix.diagonal d * Lᵀ).toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ d) := by
  let e := Lᵀ.toLinearEquiv (Pi.basisFun ℝ n) (Matrix.isUnit_det_transpose L hL)
  refine ⟨{ e with map_app' := fun x => ?_ }⟩
  change QuadraticMap.weightedSumSquares ℝ d (e x) = _
  have he : e x = Lᵀ *ᵥ x := by
    simp only [e, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply',
      Matrix.mulVecLin_apply]
  rw [he]
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- In an invertible diagonal congruence, the positive and negative eigenvalue counts
of the real Hermitian matrix equal the counts of the corresponding signs on the diagonal. -/
theorem eigenvalue_sign_counts_of_congruence {H L : Matrix n n ℝ} {d : n → ℝ}
    (hH : H.IsHermitian) (hL : IsUnit L.det) (h : H = L * Matrix.diagonal d * Lᵀ) :
    {i | 0 < hH.eigenvalues i}.ncard = {i | 0 < d i}.ncard ∧
    {i | hH.eigenvalues i < 0}.ncard = {i | d i < 0}.ncard := by
  have target : QuadraticMap.Equivalent H.toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ d) := h ▸ equivalent_weighted_sum_squares L d hL
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hU : IsUnit U.det :=
    Matrix.isUnit_det_of_left_inverse (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hdiag : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
      using hH.spectral_theorem
  have source : QuadraticMap.Equivalent H.toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ hH.eigenvalues) := by
    exact Eq.mpr (congrArg (fun A : Matrix n n ℝ =>
      QuadraticMap.Equivalent A.toQuadraticForm' (QuadraticMap.weightedSumSquares ℝ hH.eigenvalues))
      hdiag) (equivalent_weighted_sum_squares U hH.eigenvalues hU)
  exact ⟨(QuadraticForm.sigPos_of_equiv_weightedSumSquares source).symm.trans
      (QuadraticForm.sigPos_of_equiv_weightedSumSquares target),
    (QuadraticForm.sigNeg_of_equiv_weightedSumSquares source).symm.trans
      (QuadraticForm.sigNeg_of_equiv_weightedSumSquares target)⟩

end Qatlib.Foundations.SpectralForms.Inertia
