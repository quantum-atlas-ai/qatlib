/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Star states of an augmented linear system

[Li2025BeyondCondition], Definitions 3.2–3.3 and the proof of Theorem 3.9
([arXiv:2510.05588v3](https://arxiv.org/html/2510.05588v3#S3.SS2)).
We embed the edge space in the full rectangular coordinate space by filling
nonedges with zero. The signed square root of the weight at an edge is the
entry of the augmented matrix times the square root of the column degree.
This convention uses the negative right-hand side in the last column,
as in the overlap calculation in the proof of Lemma 3.6.

The results identify the two orthonormal star families, the action of the
normalized discriminant, and the energy bound for the row-star witness.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset

namespace Qatlib.Papers.QLSBeyondCond25.MainResults

variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- The degree of a column vertex in the support graph of the matrix. -/
noncomputable def columnDegree (H : Matrix M N ℝ) (j : N) : ℕ := by
  classical
  exact (univ.filter fun i => H i j ≠ 0).card

/-- The signed square root of the edge weight in the augmented matrix graph. -/
noncomputable def signedWeight (H : Matrix M N ℝ) (i : M) (j : N) : ℝ :=
  H i j * Real.sqrt (columnDegree H j)

/-- The sum of the incident edge weights at a row vertex. -/
noncomputable def weightedDegree (H : Matrix M N ℝ) (i : M) : ℝ :=
  ∑ j, (signedWeight H i j) ^ 2

/-- The normalized star at a row vertex, extended by zero off that row. -/
noncomputable def rowStar (H : Matrix M N ℝ) (i : M) (r : M) (c : N) : ℝ :=
  if r = i then signedWeight H i c / Real.sqrt (weightedDegree H i) else 0

/-- The uniform normalized star on the nonzero entries of a column. -/
noncomputable def columnStar (H : Matrix M N ℝ) (j : N) (r : M) (c : N) : ℝ := by
  classical
  exact if c = j ∧ H r j ≠ 0 then (Real.sqrt (columnDegree H j))⁻¹ else 0

/-- The real Euclidean inner product of two rectangular edge coordinate vectors. -/
noncomputable def edgeDot (x y : M → N → ℝ) : ℝ :=
  ∑ i, ∑ j, x i j * y i j

omit [Fintype N] [DecidableEq M] [DecidableEq N] in
/-- Every nonzero entry contributes its row to the column support. -/
theorem columnDegree_pos (H : Matrix M N ℝ) {i : M} {j : N} (h : H i j ≠ 0) :
    0 < columnDegree H j := by
  classical
  exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩

omit [Fintype N] [DecidableEq M] [DecidableEq N] in
/-- The squared signed weight is the squared matrix entry times the column degree. -/
theorem signedWeight_sq (H : Matrix M N ℝ) (i : M) (j : N) :
    (signedWeight H i j) ^ 2 = (H i j) ^ 2 * columnDegree H j := by
  rw [signedWeight, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

omit [DecidableEq N] in
/-- Row stars are orthonormal when no row vertex is isolated. -/
theorem rowStar_dot (H : Matrix M N ℝ) (hd : ∀ i, 0 < weightedDegree H i) (i k : M) :
    edgeDot (rowStar H i) (rowStar H k) = if i = k then 1 else 0 := by
  classical
  by_cases hik : i = k
  · subst k
    simp only [edgeDot, rowStar, ite_true, eq_self]
    rw [Finset.sum_eq_single i]
    · simp only [eq_self, ite_true]
      simp_rw [← pow_two, div_pow]
      rw [← Finset.sum_div, Real.sq_sqrt (hd i).le]
      exact div_self (hd i).ne'
    · intro r _ hr
      simp [hr]
    · simp
  · rw [ite_eq_right hik, edgeDot]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hri : r = i
    · simp [rowStar, hri, hik]
    · simp [rowStar, hri]

omit [DecidableEq M] in
/-- Column stars are orthonormal when no column vertex is isolated. -/
theorem columnStar_dot (H : Matrix M N ℝ) (hd : ∀ j, 0 < columnDegree H j) (j k : N) :
    edgeDot (columnStar H j) (columnStar H k) = if j = k then 1 else 0 := by
  classical
  by_cases hjk : j = k
  · subst k
    rw [ite_eq_left rfl, edgeDot, Finset.sum_comm, Finset.sum_eq_single j]
    · simp only [columnStar, true_and]
      have hterm (i : M) :
          (if H i j ≠ 0 then (Real.sqrt (columnDegree H j : ℝ))⁻¹ else 0) *
            (if H i j ≠ 0 then (Real.sqrt (columnDegree H j : ℝ))⁻¹ else 0) =
          if H i j ≠ 0 then (columnDegree H j : ℝ)⁻¹ else 0 := by
        split_ifs
        · rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        · exact zero_mul 0
      simp_rw [hterm, ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcast : (columnDegree H j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd j).ne'
      exact mul_inv_cancel₀ hcast
    · intro c _ hc
      simp [columnStar, hc]
    · simp
  · rw [ite_eq_right hjk, edgeDot]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c = j
    · simp [columnStar, hc, hjk]
    · simp [columnStar, hc]

/-- The star overlap recovers the signed matrix entry divided by the row normalizer. -/
theorem rowStar_columnStar_dot (H : Matrix M N ℝ) (i : M) (j : N) :
    edgeDot (rowStar H i) (columnStar H j) = H i j / Real.sqrt (weightedDegree H i) := by
  classical
  rw [edgeDot, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases h : H i j = 0
      · simp [rowStar, columnStar, h]
      · have hs : Real.sqrt (columnDegree H j : ℝ) ≠ 0 :=
          (Real.sqrt_pos.2 (Nat.cast_pos.mpr (columnDegree_pos H h))).ne'
        simp only [rowStar, columnStar, eq_self, ite_true, true_and, ite_eq_left h, signedWeight]
        calc
          _ = H i j * (Real.sqrt (columnDegree H j : ℝ) *
                (Real.sqrt (columnDegree H j : ℝ))⁻¹) / Real.sqrt (weightedDegree H i) := by
              ring
          _ = _ := by rw [mul_inv_cancel₀ hs, mul_one]
    · intro c _ hc
      simp [columnStar, hc]
    · simp
  · intro r _ hr
    simp [rowStar, hr]
  · simp

/-- Row-star overlaps with a column superposition compute the normalized matrix action.
In particular an augmented kernel vector has zero overlap with every row star. -/
theorem rowStar_column_combination (H : Matrix M N ℝ) (x : N → ℝ) (i : M) :
    (∑ j, x j * edgeDot (rowStar H i) (columnStar H j)) =
      (H *ᵥ x) i / Real.sqrt (weightedDegree H i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [rowStar_columnStar_dot, ← mul_div_assoc, mul_comm (x j)]

omit [DecidableEq M] [DecidableEq N] in
/-- The unscaled witness's squared Euclidean length is obtained from the row stars
and is bounded by column sparsity times the source energy in Theorem 3.9. -/
theorem witness_energy_bound (H : Matrix M N ℝ) (p : M → ℝ) {s : ℕ}
    (hs : ∀ j, columnDegree H j ≤ s) :
    (∑ i, ∑ j, (p i * signedWeight H i j) ^ 2) ≤
      (s : ℝ) * ∑ i, (p i) ^ 2 * ∑ j, (H i j) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_pow, signedWeight_sq, mul_comm (s : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs j)) (sq_nonneg (H i j)))
    (sq_nonneg (p i))

end Qatlib.Papers.QLSBeyondCond25.MainResults
