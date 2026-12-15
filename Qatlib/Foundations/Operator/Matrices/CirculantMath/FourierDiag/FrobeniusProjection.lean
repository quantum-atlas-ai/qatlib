/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.CirculantMath.FourierDiag.CyclicSpectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frobenius projection onto circulants

For a unitary basis matrix, deleting off-diagonal entries in its coordinates
is an orthogonal projection for the trace pairing. For the cyclic Fourier
basis, the projected matrix has the average of each cyclic diagonal as its
generating coefficient. The eigenvalues are the Fourier-coordinate diagonal
entries of the original matrix. This is the Frobenius approximation in
[Shao and Xiang, Section 2, Equations (4)–(5)](https://arxiv.org/abs/1807.04563v1).
The basis matrix here stores basis vectors in its columns, so its adjoint
is the coordinate change used in Equation (4).
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix

namespace Qatlib.Foundations.CirculantMath.FourierDiag

section UnitaryBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Keep only the diagonal entries in the coordinates of a basis matrix
`U`, whose basis vectors are its columns. -/
def basisDiagonalProjection (U A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U * Matrix.diagonal (Matrix.diag (Uᴴ * A * U)) * Uᴴ

/-- The Frobenius norm squared is the real part of the self-pairing under the trace. -/
private theorem frobenius_sq_eq_trace (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  have h (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, h, Real.rpow_two]
  exact Finset.sum_comm

/-- A zero trace pairing gives the Pythagorean identity for the Frobenius norm. -/
private theorem frobenius_sq_add_of_trace_eq_zero (A B : Matrix ι ι ℂ)
    (h : Matrix.trace (Aᴴ * B) = 0) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have h' : Matrix.trace (Bᴴ * A) = 0 := by
    calc
      _ = Matrix.trace (Aᴴ * B)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = 0 := by rw [Matrix.trace_conjTranspose, h, star_zero]
  simp only [frobenius_sq_eq_trace, Matrix.conjTranspose_add, add_mul, mul_add,
    Matrix.trace_add, h, h', add_zero, zero_add, Complex.add_re]

/-- The residual after diagonal projection is trace-orthogonal to every matrix
that is diagonal in the unitary basis. -/
theorem basis_diagonal_projection_orthogonal (U A : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d : ι → ℂ) :
    Matrix.trace ((U * Matrix.diagonal d * Uᴴ)ᴴ * (A - basisDiagonalProjection U A)) = 0 := by
  have h : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hproj : Uᴴ * basisDiagonalProjection U A * U = Matrix.diagonal (Matrix.diag (Uᴴ * A * U)) := by
    unfold basisDiagonalProjection
    calc
      _ = (Uᴴ * U) * Matrix.diagonal (Matrix.diag (Uᴴ * A * U)) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, one_mul, mul_one]
  have hdiag (i : ι) : (Uᴴ * (A - basisDiagonalProjection U A) * U) i i = 0 := by
    simp [mul_sub, sub_mul, hproj]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, hdiag]

/-- For every diagonal competitor, the excess squared Frobenius error is
exactly its squared distance to the projected matrix. -/
theorem basis_diagonal_projection_pythagorean (U A : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d : ι → ℂ) :
    ‖A - U * Matrix.diagonal d * Uᴴ‖ ^ 2 =
      ‖A - basisDiagonalProjection U A‖ ^ 2 +
        ‖basisDiagonalProjection U A - U * Matrix.diagonal d * Uᴴ‖ ^ 2 := by
  let P := basisDiagonalProjection U A
  let W := U * Matrix.diagonal d * Uᴴ
  have h : Matrix.trace ((P - W)ᴴ * (A - P)) = 0 := by
    have hP := basis_diagonal_projection_orthogonal U A hU (Matrix.diag (Uᴴ * A * U))
    change Matrix.trace (Pᴴ * (A - P)) = 0 at hP
    rw [Matrix.conjTranspose_sub, sub_mul, Matrix.trace_sub, hP,
      basis_diagonal_projection_orthogonal U A hU d, sub_zero]
  change ‖A - W‖ ^ 2 = ‖A - P‖ ^ 2 + ‖P - W‖ ^ 2
  calc
    _ = ‖(P - W) + (A - P)‖ ^ 2 := by congr 2; abel
    _ = _ := (frobenius_sq_add_of_trace_eq_zero (P - W) (A - P) h).trans (add_comm _ _)

/-- Keeping the diagonal minimizes the Frobenius error over all matrices
diagonal in the unitary basis. -/
theorem basis_diagonal_projection_minimizes (U A : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d : ι → ℂ) :
    ‖A - basisDiagonalProjection U A‖ ≤ ‖A - U * Matrix.diagonal d * Uᴴ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [basis_diagonal_projection_pythagorean U A hU]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Among matrices diagonal in the unitary basis, error at most the projected
error holds precisely for the projection itself. -/
theorem basis_diagonal_projection_unique (U A : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d : ι → ℂ) :
    ‖A - U * Matrix.diagonal d * Uᴴ‖ ≤ ‖A - basisDiagonalProjection U A‖ ↔
      U * Matrix.diagonal d * Uᴴ = basisDiagonalProjection U A := by
  constructor
  · intro h
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h
    rw [basis_diagonal_projection_pythagorean U A hU] at hsq
    have hz : ‖basisDiagonalProjection U A - U * Matrix.diagonal d * Uᴴ‖ = 0 := by
      nlinarith [sq_nonneg ‖basisDiagonalProjection U A - U * Matrix.diagonal d * Uᴴ‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · intro h
    rw [h]

end UnitaryBasis

section Cyclic

variable {n : ℕ} [NeZero n]

/-- The mean of the entries whose row minus column is the residue `d`. -/
noncomputable def cyclicDiagonalMean (A : Matrix (ZMod n) (ZMod n) ℂ) (d : ZMod n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ j : ZMod n, A (d + j) j

/-- The circulant obtained by replacing each cyclic diagonal with its mean. -/
noncomputable def circulantProjection (A : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.circulant (cyclicDiagonalMean A)

/-- The Fourier-coordinate diagonal of any matrix is the positive-exponent
transform of its cyclic diagonal means. -/
theorem cyclic_fourier_diagonal_entry (A : Matrix (ZMod n) (ZMod n) ℂ) (k : ZMod n) :
    ((cyclicFourier n)ᴴ * A * cyclicFourier n) k k =
      circulantEigenvalues (cyclicDiagonalMean A) k := by
  have hstar : star (Real.sqrt (n : ℝ) : ℂ) = (Real.sqrt (n : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hs : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicFourier, Matrix.of_apply,
    star_mul, star_inv₀, hstar,
    star_cyclic_character, neg_neg, circulantEigenvalues, cyclicDiagonalMean,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  -- For each column, translate the row index to the cyclic diagonal index.
  apply Finset.sum_congr rfl
  intro j _
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ ?_
  intro i
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [sub_mul, sub_eq_add_neg _ (j * k), AddChar.map_add_eq_mul, ← hs, mul_inv]
  ring

/-- A circulant can be reconstructed from its Fourier eigenvalues. -/
theorem circulant_eq_fourier_conjugate (c : ZMod n → ℂ) :
    Matrix.circulant c = cyclicFourier n * Matrix.diagonal (circulantEigenvalues c) *
      (cyclicFourier n)ᴴ := by
  rw [← circulant_mul_cyclic_fourier, Matrix.mul_assoc, cyclic_fourier_mul_adjoint, mul_one]

/-- The cyclic diagonal means compute the same matrix as diagonal projection
in the unitary Fourier basis. -/
theorem circulant_projection_eq_basis_diagonal_projection (A : Matrix (ZMod n) (ZMod n) ℂ) :
    circulantProjection A = basisDiagonalProjection (cyclicFourier n) A := by
  unfold circulantProjection basisDiagonalProjection
  rw [circulant_eq_fourier_conjugate]
  rw [show circulantEigenvalues (cyclicDiagonalMean A) = Matrix.diag
    ((cyclicFourier n)ᴴ * A * cyclicFourier n) from (funext (cyclic_fourier_diagonal_entry A)).symm]

/-- The projected circulant has the original matrix's Fourier diagonal as its eigenvalues. -/
theorem cyclic_fourier_diagonalizes_projection (A : Matrix (ZMod n) (ZMod n) ℂ) :
    (cyclicFourier n)ᴴ * circulantProjection A * cyclicFourier n =
      Matrix.diagonal (Matrix.diag ((cyclicFourier n)ᴴ * A * cyclicFourier n)) := by
  simp only [circulantProjection, cyclic_fourier_diagonalizes]
  rw [show circulantEigenvalues (cyclicDiagonalMean A) = Matrix.diag
    ((cyclicFourier n)ᴴ * A * cyclicFourier n) from (funext (cyclic_fourier_diagonal_entry A)).symm]

/-- The residual of the cyclic diagonal averaging projection is orthogonal
to every circulant in the trace inner product. -/
theorem circulant_projection_orthogonal (A : Matrix (ZMod n) (ZMod n) ℂ)
    (c : ZMod n → ℂ) :
    Matrix.trace ((Matrix.circulant c)ᴴ * (A - circulantProjection A)) = 0 := by
  rw [circulant_projection_eq_basis_diagonal_projection, circulant_eq_fourier_conjugate c]
  exact basis_diagonal_projection_orthogonal _ _ cyclic_fourier_mem_unitary _

/-- The Frobenius error decomposes into the optimal residual and the
distance from the projection to any competing circulant. -/
theorem circulant_projection_pythagorean (A : Matrix (ZMod n) (ZMod n) ℂ)
    (c : ZMod n → ℂ) :
    ‖A - Matrix.circulant c‖ ^ 2 =
      ‖A - circulantProjection A‖ ^ 2 + ‖circulantProjection A - Matrix.circulant c‖ ^ 2 := by
  rw [circulant_projection_eq_basis_diagonal_projection, circulant_eq_fourier_conjugate c]
  exact basis_diagonal_projection_pythagorean _ _ cyclic_fourier_mem_unitary _

/-- No circulant is closer to the input than the cyclic diagonal average. -/
theorem circulant_projection_minimizes (A : Matrix (ZMod n) (ZMod n) ℂ) (c : ZMod n → ℂ) :
    ‖A - circulantProjection A‖ ≤ ‖A - Matrix.circulant c‖ := by
  rw [circulant_projection_eq_basis_diagonal_projection, circulant_eq_fourier_conjugate c]
  exact basis_diagonal_projection_minimizes _ _ cyclic_fourier_mem_unitary _

/-- Cyclic diagonal averaging is the unique closest circulant in
Frobenius norm. -/
theorem circulant_projection_unique (A : Matrix (ZMod n) (ZMod n) ℂ) (c : ZMod n → ℂ) :
    ‖A - Matrix.circulant c‖ ≤ ‖A - circulantProjection A‖ ↔
      Matrix.circulant c = circulantProjection A := by
  rw [circulant_projection_eq_basis_diagonal_projection, circulant_eq_fourier_conjugate c]
  exact basis_diagonal_projection_unique _ _ cyclic_fourier_mem_unitary _

/-- Cyclic diagonal averaging fixes every circulant. -/
theorem circulant_projection_circulant (c : ZMod n → ℂ) :
    circulantProjection (Matrix.circulant c) = Matrix.circulant c :=
  ((circulant_projection_unique (Matrix.circulant c) c).mp (by simp)).symm

end Cyclic

end Qatlib.Foundations.CirculantMath.FourierDiag
