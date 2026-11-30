/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.MatrixGeometry.FrameBounds.ProjectionBlocks
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rectangular frame consumer tests

Concrete complex and real matrices test singular support, a strictly positive
Gram defect below one, orthogonal projection splitting, and the norm of a
nonzero row stack. An empty coefficient space exercises the zero-dimensional
endpoint of the same API.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.FrameBoundsRegression

open Matrix Qatlib.Foundations.MatrixGeometry.FrameBounds

/-- A nonzero complex frame with a zero second column. -/
private def singularFrame : Matrix (Fin 3) (Fin 2) ℂ := !![Complex.I, 0; 0, 0; 0, 0]

/-- The singular fixture has a nonzero column and kills a nonzero coefficient vector. -/
theorem singular_frame_witness :
    singularFrame 0 0 ≠ 0 ∧ (![0, 1] : Fin 2 → ℂ) ≠ 0 ∧
      singularFrame *ᵥ ![0, 1] = 0 := by
  refine ⟨Complex.I_ne_zero, ?_, ?_⟩
  · intro h
    have := congrFun h (1 : Fin 2)
    simp at this
  · funext i
    fin_cases i <;> simp [singularFrame, mulVec, dotProduct, Fin.sum_univ_two]

/-- Normalization and projection preserve the range of this rank-deficient frame. -/
theorem singular_frame_projection :
    frameProjection singularFrame * frameProjection singularFrame =
      frameProjection singularFrame ∧
    LinearMap.range (frameProjection singularFrame).toEuclideanLin =
      LinearMap.range singularFrame.toEuclideanLin :=
  ⟨frameProjection_mul_self _, frameProjection_range _⟩

section Operator

open scoped Matrix.Norms.L2Operator

/-- Scalar multiplication represented as a one-by-one matrix. -/
private def scalarMatrix (r : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => r

/-- The Euclidean operator norm of a one-by-one real matrix is the absolute value. -/
private theorem norm_scalarMatrix (r : ℝ) : ‖scalarMatrix r‖ = |r| := by
  rw [scalarMatrix, l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs]

/-- A rectangular real frame with a non-unit column. -/
private noncomputable def shortColumn : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 2; 0]

/-- The fixture has Gram defect exactly three quarters. -/
theorem short_column_defect : ‖shortColumnᴴ * shortColumn - 1‖ = (3 / 4 : ℝ) := by
  have h : shortColumnᴴ * shortColumn - 1 = scalarMatrix (-3 / 4) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [shortColumn, scalarMatrix, mul_apply, Fin.sum_univ_two]
  rw [h, norm_scalarMatrix]
  norm_num

/-- The non-unit column admits an exact correction and the quantitative operator estimate. -/
theorem short_column_normalized :
    (normalizeFrame shortColumn)ᴴ * normalizeFrame shortColumn = 1 ∧
    ‖shortColumn - normalizeFrame shortColumn‖ ≤ (3 / 4 : ℝ) := by
  constructor
  · apply normalizeFrame_gram_eq_one
    rw [short_column_defect]
    norm_num
  · exact (norm_sub_normalizeFrame_le _).trans_eq short_column_defect

/-- The stack of the scalar rows three and four satisfies the Euclidean bound five. -/
theorem three_four_stack_bound :
    ‖fromRows (scalarMatrix 3) (scalarMatrix 4)‖ ≤ 5 := by
  have h (r : ℝ) (hr : 0 ≤ r) : ‖scalarMatrix r‖ ≤ r := by
    rw [norm_scalarMatrix, abs_of_nonneg hr]
  have hs : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (norm_fromRows_le _ _ (h 3 (by norm_num)) (h 4 (by norm_num))).trans_eq hs

end Operator

/-- The orthogonal projector onto the first coordinate in a two-dimensional space. -/
private def firstCoordinate : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]

/-- The three-term split applies to nontrivial projections and a matrix with all entries nonzero. -/
theorem concrete_projection_split :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
    let P := firstCoordinate
    let X := Z * P
    let Y := P * Z * (1 - P)
    let W := (1 - P) * Z * (1 - P)
    X + Y + W = Z ∧ (Xᴴ * Y).trace = 0 ∧ (Xᴴ * W).trace = 0 ∧ (Yᴴ * W).trace = 0 := by
  have hstar : firstCoordinateᴴ = firstCoordinate := by
    simp [firstCoordinate]
  have hsq : firstCoordinate * firstCoordinate = firstCoordinate := by
    rw [firstCoordinate, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num
  exact projection_split _ _ _ hstar hsq hstar hsq

/-- With no columns, the column-range projection and trace norm are zero. -/
theorem empty_coefficient_space (A : Matrix (Fin 2) (Fin 0) ℝ) :
    frameProjection A = 0 ∧ frameTraceNorm A = 0 := by
  constructor
  · ext i j
    simp [frameProjection, mul_apply]
  · rw [frameTraceNorm_eq_sum]
    simp

#print axioms singular_frame_witness
#print axioms singular_frame_projection
#print axioms short_column_normalized
#print axioms norm_rowGram_sub_projection_le
#print axioms normalizeFrame_gram
#print axioms normalizeFrame_mul_sqrt
#print axioms norm_normalizeFrame_le_one
#print axioms concrete_projection_split
#print axioms frobenius_sq_projection_split
#print axioms norm_fromCols_le
#print axioms three_four_stack_bound
#print axioms frameTraceNorm_fromRows_le
#print axioms empty_coefficient_space

end QatlibTests.FrameBoundsRegression
