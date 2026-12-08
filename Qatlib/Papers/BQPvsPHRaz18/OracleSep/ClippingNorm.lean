/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.GaussianScore

@[expose] public section

/-!
# Finite Walsh score and pointwise clipping

Column orthogonality and the finite Cauchy–Schwarz inequality control
the two terms of the clipped bilinear form. The scalar clipping error
is dominated by the fourth power divided by sixteen.
-/

namespace Qatlib.Papers.BQPvsPHRaz18.OracleSep

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel

/-- A rectangular real matrix with orthonormal columns preserves squared Euclidean length. -/
theorem orthogonal_square_sum {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (H : Matrix I J ℝ) (hH : Hᵀ * H = 1) (y : J → ℝ) :
    (∑ i, (H *ᵥ y) i ^ 2) = ∑ j, (y j) ^ 2 := by
  calc
    _ = (H *ᵥ y) ⬝ᵥ (H *ᵥ y) := by simp only [dotProduct, pow_two]
    _ = y ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ y)) := (Matrix.dotProduct_transpose_mulVec H y (H *ᵥ y)).symm
    _ = y ⬝ᵥ y := by rw [Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
    _ = _ := by simp only [dotProduct, pow_two]

/-- Cauchy–Schwarz for a finite bilinear form with orthonormal columns. -/
theorem orthogonal_bilinear_bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (H : Matrix I J ℝ) (hH : Hᵀ * H = 1) (x : I → ℝ) (y : J → ℝ) :
    |x ⬝ᵥ (H *ᵥ y)| ≤ Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ j, (y j) ^ 2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i)),
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (y j)), sq_abs]
  simpa only [dotProduct, orthogonal_square_sum H hH y] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (H *ᵥ y)

/-- Clipping decreases the squared coordinate and its squared error is at most the fourth power divided by sixteen. -/
theorem truncation_quartic (x : ℝ) :
    trnc x ^ 2 ≤ x ^ 2 ∧ (x - trnc x) ^ 2 ≤ x ^ 4 / 16 := by
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  unfold trnc
  rcases le_total x (-1) with hlo | hlo
  · rw [max_eq_left hlo, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ -1 - x by linarith) (show 0 ≤ 1 - x by linarith)]
    · have h : 4 * (-1 - x) ≤ x ^ 2 := by nlinarith [sq_nonneg (x + 2)]
      have h' := (sq_le_sq₀ (by linarith : 0 ≤ 4 * (-1 - x)) hsq).mpr h
      nlinarith only [h']
  · rw [max_eq_right hlo]
    rcases le_total x 1 with hhi | hhi
    · rw [min_eq_right hhi]
      constructor
      · rfl
      · nlinarith [sq_nonneg (x ^ 2)]
    · rw [min_eq_left hhi]
      constructor
      · nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ x + 1 by linarith)]
      · have h : 4 * (x - 1) ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
        have h' := (sq_le_sq₀ (by linarith : 0 ≤ 4 * (x - 1)) hsq).mpr h
        nlinarith only [h']

/-- The score form's change is controlled by the two coordinate-block errors. -/
theorem orthogonal_bilinear_difference {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (H : Matrix I J ℝ) (hH : Hᵀ * H = 1)
    (x x' : I → ℝ) (y y' : J → ℝ) :
    |x' ⬝ᵥ (H *ᵥ y') - x ⬝ᵥ (H *ᵥ y)| ≤
      Real.sqrt (∑ i, ((x' - x) i) ^ 2) * Real.sqrt (∑ j, (y' j) ^ 2) +
        Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ j, ((y' - y) j) ^ 2) := by
  have hd : x' ⬝ᵥ (H *ᵥ y') - x ⬝ᵥ (H *ᵥ y) =
      (x' - x) ⬝ᵥ (H *ᵥ y') + x ⬝ᵥ (H *ᵥ (y' - y)) := by
    rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
    ring
  rw [hd]
  exact (abs_add_le _ _).trans (add_le_add
    (orthogonal_bilinear_bound H hH (x' - x) y')
    (orthogonal_bilinear_bound H hH x (y' - y)))

/-- The finite score is its normalized Walsh bilinear form. -/
private theorem score_as_dot {n : ℕ} (z : EuclideanSpace ℝ (PIdx n)) :
    score z = (N n : ℝ)⁻¹ *
      ((fun i : Idx n => z (.inl i)) ⬝ᵥ (sourceWalsh n *ᵥ (fun j => z (.inr j)))) := by
  unfold score
  congr 1
  simp only [dotProduct, Matrix.mulVec, sourceWalsh, Finset.mul_sum, mul_assoc]

/-- The squared-length root of a transformed half of the Gaussian vector. -/
noncomputable def halfNorm {n : ℕ} (side : Idx n → PIdx n) (f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (PIdx n)) : ℝ :=
  Real.sqrt (∑ i, (f (z (side i))) ^ 2)

/-- The normalized score's clipping error is bounded by two finite block products. -/
theorem score_clip_pointwise {n : ℕ} (z : EuclideanSpace ℝ (PIdx n)) :
    |score (trncVec z) - score z| ≤
      (N n : ℝ)⁻¹ *
        (halfNorm Sum.inl (fun x => trnc x - x) z * halfNorm Sum.inr trnc z +
          halfNorm Sum.inl id z * halfNorm Sum.inr (fun x => trnc x - x) z) := by
  rw [score_as_dot, score_as_dot, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (N n : ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [halfNorm, trncVec, WithLp.ofLp_toLp, Pi.sub_apply, id_eq] using
    orthogonal_bilinear_difference (sourceWalsh n) (source_walsh_gram n)
      (fun i => z (Sum.inl i)) (fun i => trnc (z (Sum.inl i)))
      (fun j => z (Sum.inr j)) (fun j => trnc (z (Sum.inr j)))


end Qatlib.Papers.BQPvsPHRaz18.OracleSep
