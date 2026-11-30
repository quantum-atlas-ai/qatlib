/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Least-squares invariance under inconsistent row padding

For [ChenGaoBoolean2017], Lemma 2.8, appending zero rows and any additional right-hand
side preserves the Gram matrix and the Euclidean minimum-norm least-squares solutions.
This includes padding by the paper's equations `0x = 1`. The comparison is for the
ideal linear-algebra solution, before quantum state preparation and approximation.
See [arXiv:1712.06239v3](https://arxiv.org/abs/1712.06239v3).
-/

@[expose] public section

namespace Qatlib.Papers.BoolEquation17.MainResults.LeastSquaresPadding

open scoped BigOperators

variable {m k n : Type*} [Fintype m] [Fintype k]

/-- Append a block of zero rows to a complex matrix. -/
def appendZeroRows (A : Matrix m n ℂ) : Matrix (m ⊕ k) n ℂ :=
  fun
  | .inl i => A i
  | .inr _ => fun _ => 0

/-- A least-squares solution having smallest Euclidean norm among all residual minimizers. -/
def IsMinNormLeastSquares [Fintype n] (A : Matrix m n ℂ) (b : m → ℂ) (x : n → ℂ) : Prop :=
  let residual := fun y => ‖(WithLp.toLp 2 (A.mulVec y - b) : EuclideanSpace ℂ m)‖
  (∀ y, residual x ≤ residual y) ∧
    ∀ y, (∀ z, residual y ≤ residual z) →
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ≤
        ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖

/-- Appending zero rows preserves the Gram matrix, hence preserves its spectral data. -/
theorem gram_append_zero_rows (A : Matrix m n ℂ) :
    (appendZeroRows (k := k) A).conjTranspose * appendZeroRows A = A.conjTranspose * A := by
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, appendZeroRows]

variable [Fintype n]

/-- The squared Euclidean residual increases by the squared norm of the appended target. -/
private theorem residual_sq_append_zero_rows (A : Matrix m n ℂ) (b : m → ℂ)
    (c : k → ℂ) (x : n → ℂ) :
    ‖(WithLp.toLp 2 ((appendZeroRows A).mulVec x - Sum.elim b c) :
      EuclideanSpace ℂ (m ⊕ k))‖ ^ 2 =
      ‖(WithLp.toLp 2 (A.mulVec x - b) : EuclideanSpace ℂ m)‖ ^ 2 +
        ‖(WithLp.toLp 2 c : EuclideanSpace ℂ k)‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, appendZeroRows, Matrix.mulVec,
    dotProduct]

/-- A vector is a Euclidean minimum-norm least-squares solution exactly when it is
one after appending zero rows with arbitrary targets, including all-one targets. -/
theorem min_norm_least_squares_append_zero_rows_iff
    (A : Matrix m n ℂ) (b : m → ℂ) (c : k → ℂ) (x : n → ℂ) :
    IsMinNormLeastSquares (appendZeroRows A) (Sum.elim b c) x ↔
      IsMinNormLeastSquares A b x := by
  have compare (y z : n → ℂ) :
      ‖(WithLp.toLp 2 ((appendZeroRows A).mulVec y - Sum.elim b c) :
        EuclideanSpace ℂ (m ⊕ k))‖ ≤
      ‖(WithLp.toLp 2 ((appendZeroRows A).mulVec z - Sum.elim b c) :
        EuclideanSpace ℂ (m ⊕ k))‖ ↔
      ‖(WithLp.toLp 2 (A.mulVec y - b) : EuclideanSpace ℂ m)‖ ≤
      ‖(WithLp.toLp 2 (A.mulVec z - b) : EuclideanSpace ℂ m)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      residual_sq_append_zero_rows, residual_sq_append_zero_rows, add_le_add_iff_right,
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [IsMinNormLeastSquares, compare]

end Qatlib.Papers.BoolEquation17.MainResults.LeastSquaresPadding
