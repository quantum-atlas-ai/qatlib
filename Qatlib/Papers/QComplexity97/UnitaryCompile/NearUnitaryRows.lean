/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QComplexity97.PrecisionModel.UnitaryNorms

@[expose] public section

/-!
# Row norms and overlaps of nearly unitary matrices

[BernsteinVazirani1997], Lemma 6.1.3 in the author manuscript dated 8 September
1997, bounds row norms and off-diagonal row overlaps in terms of Euclidean
operator-norm error. Estimating the full left Gram matrix gives the same row
norm bounds and the stronger overlap bound `2ε + ε²`.

<https://people.eecs.berkeley.edu/~vazirani/pubs/bv.pdf#page=30>
-/

namespace Qatlib.Papers.QComplexity97.UnitaryCompile

open Matrix
open Qatlib.Papers.QComplexity97.PrecisionModel (unitary_opNorm_eq_one)
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ}

/-- The conjugated row of the matrix as a vector in Euclidean space. -/
noncomputable def conjugateRow (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    EuclideanSpace ℂ (Fin d) :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) Aᴴ (EuclideanSpace.basisFun (Fin d) ℂ i)

/-- Evaluating on a unit coordinate identifies each matrix entry and bounds its magnitude by
the Euclidean operator norm. -/
private theorem entry_norm_le (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ‖A i j‖ ≤ ‖A‖ := by
  let e := EuclideanSpace.basisFun (Fin d) ℂ j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.norm_eq_one j
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A
  have hentry : (T e) i = A i j := by
    dsimp [T]
    rw [show WithLp.ofLp e = Pi.single j (1 : ℂ) by
      simp [e, EuclideanSpace.basisFun_apply], Matrix.mulVec_single_one]
    rfl
  rw [← hentry]
  exact (PiLp.norm_apply_le (T e) i).trans
    (by simpa [T, Matrix.l2_opNorm_toEuclideanCLM, he] using T.le_opNorm e)

/-- Nearness to a unitary in Euclidean operator norm controls every row's Euclidean norm and
every pair of distinct rows' complex overlap ([BernsteinVazirani1997], Lemma 6.1.3). -/
theorem near_unitary_row_bounds [NeZero d] (A U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (ε : ℝ) (hε : ‖A - U‖ ≤ ε) :
    (∀ i, 1 - ε ≤ ‖conjugateRow A i‖ ∧ ‖conjugateRow A i‖ ≤ 1 + ε) ∧
    (∀ i j, i ≠ j → ‖(A * Aᴴ) i j‖ ≤ 2 * ε + 3 * ε ^ 2) := by
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hUnorm : ‖U‖ = 1 := unitary_opNorm_eq_one U (Unitary.star_mul_self_of_mem hU)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  constructor
  · intro i
    let e := EuclideanSpace.basisFun (Fin d) ℂ i
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.norm_eq_one i
    have hrow (M : Matrix (Fin d) (Fin d) ℂ) : ‖conjugateRow M i‖ ≤ ‖M‖ := by
      simpa [conjugateRow, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_conjTranspose, e, he]
        using (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) Mᴴ).le_opNorm e
    let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
    have hback : T U (conjugateRow U i) = e := by
      change T U (T Uᴴ e) = e
      rw [← _root_.mul_apply_eq_comp, ← map_mul, hUU, map_one]
      rfl
    have hUrow : ‖conjugateRow U i‖ = 1 := by
      have h := (T U).le_opNorm (conjugateRow U i)
      rw [hback, he] at h
      dsimp [T] at h
      rw [Matrix.l2_opNorm_toEuclideanCLM, hUnorm, one_mul] at h
      exact le_antisymm ((hrow U).trans_eq hUnorm) h
    have hdelta : ‖conjugateRow A i - conjugateRow U i‖ ≤ ε := by
      simpa [conjugateRow, Matrix.conjTranspose_sub, map_sub, _root_.sub_apply] using
        (hrow (A - U)).trans hε
    have habs := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hdelta))
    rw [hUrow] at habs
    constructor <;> linarith [habs.1, habs.2]
  · intro i j hij
    have hA : ‖A‖ ≤ 1 + ε := by
      have h := norm_add_le (A - U) U
      rw [sub_add_cancel, hUnorm] at h
      linarith
    have hd : ‖Aᴴ - Uᴴ‖ ≤ ε := by
      rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
      exact hε
    have hsplit : A * Aᴴ - 1 = (A - U) * Aᴴ + U * (Aᴴ - Uᴴ) := by
      rw [← hUU, Matrix.sub_mul, Matrix.mul_sub]
      abel
    calc
      ‖(A * Aᴴ) i j‖ = ‖(A * Aᴴ - 1) i j‖ := by simp [hij]
      _ ≤ ‖A * Aᴴ - 1‖ := entry_norm_le _ _ _
      _ ≤ ‖A - U‖ * ‖A‖ + ‖U‖ * ‖Aᴴ - Uᴴ‖ := by
        rw [hsplit]
        simpa only [Matrix.l2_opNorm_conjTranspose] using (norm_add_le _ _).trans
          (add_le_add (Matrix.l2_opNorm_mul (A - U) Aᴴ) (Matrix.l2_opNorm_mul U (Aᴴ - Uᴴ)))
      _ ≤ ε * (1 + ε) + 1 * ε := by
        rw [hUnorm]
        exact add_le_add (mul_le_mul hε hA (norm_nonneg _) hε0)
          (mul_le_mul_of_nonneg_left hd zero_le_one)
      _ ≤ 2 * ε + 3 * ε ^ 2 := by nlinarith

end Qatlib.Papers.QComplexity97.UnitaryCompile
