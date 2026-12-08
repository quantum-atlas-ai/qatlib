/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Determinant square roots in Gaussian integrals

[The fixed preprint](https://arxiv.org/pdf/2508.07155v1), Appendix A, uses a scalar
principal square root of the total determinant. The positive-real-part diagonal
example below computes the complex Lebesgue integral and the printed expression
separately. Their signs differ in nine dimensions.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators Matrix
open MeasureTheory

namespace Qatlib.Papers.GaussBargmann25.MainResults

/-- The scalar coefficient of each independent quadratic direction in the witness. -/
noncomputable def gaussianCoefficient : ℂ := 1 + Complex.I

/-- The scalar principal root used in the printed expression. -/
noncomputable def principalRoot (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

/-- The scalar principal square root squares to its argument. -/
theorem principal_root_sq (z : ℂ) : principalRoot z ^ (2 : ℕ) = z := by
  simp [principalRoot]

/-- The scalar principal root of a right-half-plane argument has positive real part. -/
theorem principal_root_re_pos {z : ℂ} (h : 0 < z.re) : 0 < (principalRoot z).re := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  have ha : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  have hi : (Complex.log z * (2⁻¹ : ℂ)).im = z.arg / 2 := by
    rw [Complex.mul_im, Complex.log_im]
    norm_num [Complex.inv_im, Complex.inv_re]
    ring
  rw [principalRoot, Complex.cpow_def_of_ne_zero hz, Complex.exp_re, hi]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have hb := abs_lt.mp ha
  constructor <;> linarith [Real.pi_pos]

/-- The diagonal matrix on the actual real coordinate space of the integral. -/
noncomputable def diagonalQuadratic (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun _ ↦ gaussianCoefficient

/-- The diagonal quadratic matrix is symmetric. -/
theorem diagonal_quadratic_symmetric (n : ℕ) :
    (diagonalQuadratic n)ᵀ = diagonalQuadratic n := by
  simp [diagonalQuadratic]

/-- The real part of the diagonal quadratic matrix is the identity. -/
theorem diagonal_quadratic_real_part (n : ℕ) :
    (diagonalQuadratic n).map Complex.re = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [diagonalQuadratic, gaussianCoefficient]
  · simp [diagonalQuadratic, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- The determinant of the diagonal quadratic matrix is the product of its coefficients. -/
theorem diagonal_quadratic_det (n : ℕ) :
    (diagonalQuadratic n).det = gaussianCoefficient ^ n := by
  simp [diagonalQuadratic, Matrix.det_diagonal]

/-- The one-dimensional integrand uses the same factor one half as the source. -/
noncomputable def gaussianLine (x : ℝ) : ℂ :=
  Complex.exp (-(gaussianCoefficient / 2) * (x : ℂ) ^ (2 : ℕ))

/-- The diagonal zero-linear-term Gaussian integrand in real coordinates. -/
noncomputable def gaussianDiagonal (n : ℕ) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (-(gaussianCoefficient / 2) * ∑ i, (x i : ℂ) ^ (2 : ℕ))

/-- The coordinate formula is the quadratic form of the diagonal matrix used by the source. -/
theorem gaussian_diagonal_from_matrix (n : ℕ) (x : Fin n → ℝ) :
    gaussianDiagonal n x =
      Complex.exp (-(1 / 2 : ℂ) *
        dotProduct (fun i ↦ (x i : ℂ)) (diagonalQuadratic n *ᵥ fun i ↦ (x i : ℂ))) := by
  unfold gaussianDiagonal diagonalQuadratic
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Each independent Gaussian coordinate contributes one common factor. -/
theorem gaussian_diagonal_product (n : ℕ) (x : Fin n → ℝ) :
    gaussianDiagonal n x = ∏ i, gaussianLine (x i) := by
  unfold gaussianDiagonal gaussianLine
  rw [Finset.mul_sum, Complex.exp_sum]

/-- The one-dimensional source witness is absolutely integrable. -/
theorem gaussian_line_integrable : Integrable gaussianLine := by
  apply integrable_cexp_neg_mul_sq
  norm_num [gaussianCoefficient, Complex.div_re, Complex.normSq_apply]

/-- Every finite diagonal witness is absolutely integrable. -/
theorem gaussian_diagonal_integrable (n : ℕ) : Integrable (gaussianDiagonal n) := by
  change Integrable (fun x : Fin n → ℝ ↦ gaussianDiagonal n x)
  simp_rw [gaussian_diagonal_product]
  exact Integrable.fintype_prod (fun _ : Fin n ↦ gaussian_line_integrable)

/-- Fubini identifies the actual Lebesgue mass with a power of the one-dimensional mass. -/
theorem gaussian_diagonal_integral (n : ℕ) :
    (∫ x : Fin n → ℝ, gaussianDiagonal n x) = (∫ x : ℝ, gaussianLine x) ^ n := by
  simp_rw [gaussian_diagonal_product]
  simpa using integral_fintype_prod_volume_eq_pow (ι := Fin n) gaussianLine

/-- The positive real normalization of the one-dimensional Gaussian formula. -/
noncomputable def gaussianScale : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)

/-- The line integral equals the correctly selected scalar root expression. -/
theorem gaussian_line_integral :
    (∫ x : ℝ, gaussianLine x) = gaussianScale / principalRoot gaussianCoefficient := by
  have hq : 0 < gaussianCoefficient.re := by norm_num [gaussianCoefficient]
  have hb : 0 < (gaussianCoefficient / 2).re := by
    norm_num [gaussianCoefficient, Complex.div_re, Complex.normSq_apply]
  have hq0 : gaussianCoefficient ≠ 0 := by
    rintro he
    simp [he] at hq
  have hscale : gaussianScale ^ (2 : ℕ) = (2 * Real.pi : ℝ) := by
    rw [gaussianScale, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hsq : (gaussianScale / principalRoot gaussianCoefficient) ^ (2 : ℕ) =
      (Real.pi : ℂ) / (gaussianCoefficient / 2) := by
    rw [div_pow, hscale, principal_root_sq]
    push_cast
    field_simp
  have hpos : 0 < (gaussianScale / principalRoot gaussianCoefficient).re := by
    have hs := principal_root_re_pos hq
    have hs0 : principalRoot gaussianCoefficient ≠ 0 := by
      rintro he
      simp [he] at hs
    rw [Complex.div_re]
    have hscale_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    simpa [gaussianScale] using
      (div_pos (mul_pos hscale_pos hs) (Complex.normSq_pos.mpr hs0))
  simp only [gaussianLine]
  rw [integral_gaussian_complex hb, one_div, ← hsq]
  exact Complex.sq_cpow_two_inv hpos

/-- The expression printed in Lemma 1 at zero linear term and this diagonal matrix. -/
noncomputable def printedGaussianMass (n : ℕ) : ℂ :=
  (Real.sqrt ((2 * Real.pi) ^ n) : ℂ) / principalRoot (diagonalQuadratic n).det

/-- The fourth power of q is the negative real number minus four. -/
theorem gaussian_coefficient_pow_four : gaussianCoefficient ^ (4 : ℕ) = -4 := by
  apply Complex.ext <;>
    norm_num [gaussianCoefficient, pow_succ, Complex.mul_re, Complex.mul_im]

/-- The ninth power of q is sixteen times q and is again in the first quadrant. -/
theorem gaussian_coefficient_pow_nine :
    gaussianCoefficient ^ (9 : ℕ) = 16 * gaussianCoefficient := by
  rw [show (9 : ℕ) = 4 * 2 + 1 by norm_num, pow_succ, pow_mul, gaussian_coefficient_pow_four]
  norm_num

/-- The positive square root of the determinant in nine dimensions is four times the line root. -/
theorem diagonal_nine_principal_root :
    principalRoot (diagonalQuadratic 9).det = 4 * principalRoot gaussianCoefficient := by
  have hq : 0 < gaussianCoefficient.re := by norm_num [gaussianCoefficient]
  have hs := principal_root_re_pos hq
  have hp : 0 < (4 * principalRoot gaussianCoefficient).re := by
    simpa [Complex.mul_re] using (mul_pos (by norm_num : (0 : ℝ) < 4) hs)
  have he : (4 * principalRoot gaussianCoefficient) ^ (2 : ℕ) =
      (diagonalQuadratic 9).det := by
    rw [mul_pow, principal_root_sq, diagonal_quadratic_det, gaussian_coefficient_pow_nine]
    norm_num
  rw [← he, principalRoot]
  exact Complex.sq_cpow_two_inv hp

/-- The ninth power of the common line root has the opposite sign. -/
theorem gaussian_line_root_nine :
    principalRoot gaussianCoefficient ^ (9 : ℕ) = -(4 * principalRoot gaussianCoefficient) := by
  rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, pow_succ, pow_mul,
    principal_root_sq, gaussian_coefficient_pow_four]
  ring

/-- The diagonal nine-dimensional Gaussian integral is the negative of the printed value. -/
theorem gaussian_nine_signed_integral :
    (∫ x : Fin 9 → ℝ, gaussianDiagonal 9 x) = -printedGaussianMass 9 := by
  have hscale : (Real.sqrt ((2 * Real.pi) ^ (9 : ℕ)) : ℂ) = gaussianScale ^ (9 : ℕ) := by
    rw [gaussianScale, ← Complex.ofReal_pow, Complex.ofReal_inj]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm 9 2, pow_mul,
      Real.sq_sqrt (by positivity)]
  rw [gaussian_diagonal_integral, gaussian_line_integral, div_pow, gaussian_line_root_nine,
    printedGaussianMass, hscale, diagonal_nine_principal_root, div_neg_eq_neg_div]

/-- The printed principal-determinant formula fails for the admissible diagonal example. -/
theorem gaussian_nine_refutes_printed_integral :
    (∫ x : Fin 9 → ℝ, gaussianDiagonal 9 x) ≠ printedGaussianMass 9 := by
  have hq : 0 < gaussianCoefficient.re := by norm_num [gaussianCoefficient]
  have hs := principal_root_re_pos hq
  have hs0 : principalRoot gaussianCoefficient ≠ 0 := by
    rintro h
    simp [h] at hs
  have hp : printedGaussianMass 9 ≠ 0 := by
    rw [printedGaussianMass, diagonal_nine_principal_root]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne')
      (mul_ne_zero (by norm_num) hs0)
  rw [gaussian_nine_signed_integral]
  intro h
  have hh : 2 * printedGaussianMass 9 = 0 := by linear_combination -h
  exact hp ((mul_eq_zero.mp hh).resolve_left (by norm_num))

/-- The one-mode, three-input matrix from Eq. (18), with the source's symplectic sign. -/
noncomputable def eq18OneMode : Matrix (Fin 4) (Fin 4) ℂ :=
  !![11, 0, 1, Complex.I;
    0, 11 / 10, -Complex.I, 1;
    1, -Complex.I, 121 / 20, -99 / 20;
    Complex.I, 1, -99 / 20, 121 / 20]

/-- The determinant for the three specified positive, determinant-one covariances. -/
theorem eq18_one_mode_det :
    eq18OneMode.det = (14641 + 9801 * Complex.I) / 100 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  apply Complex.ext <;>
    norm_num [eq18OneMode, Fin.succAbove, Fin.castSucc, Fin.succ, Complex.div_re,
      Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

/-- The block ordering by physical mode for twelve independent copies of Eq. (18). -/
noncomputable def eq18TwelveModes : Matrix (Fin 4 × Fin 12) (Fin 4 × Fin 12) ℂ :=
  Matrix.blockDiagonal fun _ ↦ eq18OneMode

/-- The printed determinant after mode replication is the twelfth power of the one-mode determinant. -/
theorem eq18_twelve_modes_det : eq18TwelveModes.det = eq18OneMode.det ^ (12 : ℕ) := by
  simp [eq18TwelveModes, Matrix.det_blockDiagonal]

/-- The exact one-mode determinant is in the first quadrant and its sixth power in the third. -/
theorem eq18_det_quadrants :
    0 < eq18OneMode.det.re ∧ 0 < eq18OneMode.det.im ∧
      (eq18OneMode.det ^ (6 : ℕ)).re < 0 ∧
      (eq18OneMode.det ^ (6 : ℕ)).im < 0 := by
  rw [eq18_one_mode_det]
  norm_num [pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im]

/-- The scalar root after replication is the opposite of the twelfth power of the line root. -/
theorem eq18_replica_root_sign :
    principalRoot eq18TwelveModes.det = -(principalRoot eq18OneMode.det ^ (12 : ℕ)) := by
  have hroot : principalRoot eq18OneMode.det ^ (12 : ℕ) = eq18OneMode.det ^ (6 : ℕ) := by
    rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, principal_root_sq]
  have hre : 0 < (-(eq18OneMode.det ^ (6 : ℕ))).re := by
    rw [Complex.neg_re]
    exact neg_pos.mpr eq18_det_quadrants.2.2.1
  have hsq : (-(eq18OneMode.det ^ (6 : ℕ))) ^ (2 : ℕ) = eq18TwelveModes.det := by
    rw [eq18_twelve_modes_det, neg_sq, ← pow_mul]
  rw [hroot, ← hsq, principalRoot]
  exact Complex.sq_cpow_two_inv hre

/-- The zero-displacement expression printed in Eq. (17) for a single mode and three inputs. -/
noncomputable def printedOneModeTrace : ℂ :=
  4 / principalRoot eq18OneMode.det

/-- The zero-displacement expression printed in Eq. (17) for twelve product modes. -/
noncomputable def printedTwelveModeTrace : ℂ :=
  (4 : ℂ) ^ (12 : ℕ) / principalRoot eq18TwelveModes.det

/-- The two printed expressions are incompatible with tensor multiplicativity of the trace. -/
theorem eq17_disagrees_with_tensor_product :
    printedTwelveModeTrace ≠ printedOneModeTrace ^ (12 : ℕ) := by
  have hs := principal_root_re_pos eq18_det_quadrants.1
  have hs0 : principalRoot eq18OneMode.det ≠ 0 := by
    rintro h
    simp [h] at hs
  have hp : printedOneModeTrace ≠ 0 := div_ne_zero (by norm_num) hs0
  have hsign : printedTwelveModeTrace = -(printedOneModeTrace ^ (12 : ℕ)) := by
    rw [printedTwelveModeTrace, eq18_replica_root_sign, div_neg_eq_neg_div,
      printedOneModeTrace, div_pow]
  rw [hsign]
  intro h
  have hh : 2 * printedOneModeTrace ^ (12 : ℕ) = 0 := by linear_combination -h
  exact pow_ne_zero 12 hp ((mul_eq_zero.mp hh).resolve_left (by norm_num))

end Qatlib.Papers.GaussBargmann25.MainResults
