/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Weighted translation average of adversary matrices

For a finite additive group, averaging translates of a real matrix with the two coordinate
weights of a unit vector preserves a constant eigenvalue as a row sum. The weighted average is
invariant under simultaneous translation. A compression of a block-diagonal matrix bounds each
of its filtered operator norms, as needed in the symmetry reduction of [ChildsLee2008], §4.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace Qatlib.Concepts.AdversaryBounds.OptimizedAdv.TranslationAverage

variable {A : Type*} [Fintype A] [AddGroup A]

/-- Sum the translates of the matrix weighted on both sides by the translated vector. -/
def translationAverage (v : A → ℝ) (M : Matrix A A ℝ) : Matrix A A ℝ :=
  fun x y => ∑ g, v (x + g) * M (x + g) (y + g) * v (y + g)

/-- Simultaneously translating the row and column leaves the weighted average unchanged. -/
theorem translation_average_apply_add (v : A → ℝ) (M : Matrix A A ℝ) (x y h : A) :
    translationAverage v M (x + h) (y + h) = translationAverage v M x y := by
  unfold translationAverage
  refine Fintype.sum_equiv (Equiv.addLeft h) _ _ fun g => ?_
  simp only [Equiv.coe_addLeft, add_assoc]

/-- A real symmetric matrix has a real symmetric weighted translation average. -/
theorem translation_average_isHermitian (v : A → ℝ) {M : Matrix A A ℝ}
    (hM : M.IsHermitian) : (translationAverage v M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [star_trivial, translationAverage]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hsym : M (y + g) (x + g) = M (x + g) (y + g) := by
    simpa only [star_trivial] using hM.apply (x + g) (y + g)
  rw [hsym]
  ring

/-- When all translated entries at a pair vanish, the average also vanishes at that pair. -/
theorem translation_average_apply_eq_zero (v : A → ℝ) (M : Matrix A A ℝ) (x y : A)
    (h : ∀ g, M (x + g) (y + g) = 0) : translationAverage v M x y = 0 := by
  simp [translationAverage, h]

/-- Entrywise nonnegative matrices and vectors give entrywise nonnegative averages. -/
theorem translation_average_nonneg (v : A → ℝ) (M : Matrix A A ℝ)
    (hv : ∀ x, 0 ≤ v x) (hM : ∀ x y, 0 ≤ M x y) (x y : A) :
    0 ≤ translationAverage v M x y :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (hv _) (hM _ _)) (hv _)

/-- Every row sum of the weighted translation average equals the quadratic form of
the original matrix at the weight vector. -/
theorem translation_average_row_sum_eq_quadratic (v : A → ℝ) (M : Matrix A A ℝ) (x : A) :
    ∑ y, translationAverage v M x y = ∑ z, v z * (M *ᵥ v) z := by
  simp only [translationAverage]
  rw [Finset.sum_comm]
  calc
    _ = ∑ g, v (x + g) * (M *ᵥ v) (x + g) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun y => ?_
      change v (x + g) * M (x + g) (y + g) * v (y + g) =
        v (x + g) * (M (x + g) (y + g) * v (y + g))
      exact mul_assoc _ _ _
    _ = ∑ z, v z * (M *ᵥ v) z :=
      Equiv.sum_comp (Equiv.addLeft x) (fun z => v z * (M *ᵥ v) z)

/-- A unit eigenvector of the original matrix yields a constant row sum equal to its
eigenvalue in the translation average. -/
theorem translation_average_row_sum (v : A → ℝ) (M : Matrix A A ℝ) {eigenvalue : ℝ}
    (hv : ∑ x, v x ^ 2 = 1) (hMv : M *ᵥ v = eigenvalue • v) (x : A) :
    ∑ y, translationAverage v M x y = eigenvalue := by
  rw [translation_average_row_sum_eq_quadratic, hMv]
  calc
    _ = eigenvalue * (∑ z, v z ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    _ = eigenvalue := by rw [hv, mul_one]

/-- Embed a coordinate into the disjoint union of its translates, weighted by `v`. -/
private def translationEmbedding [DecidableEq A] (v : A → ℝ) : Matrix (A × A) A ℝ :=
  fun p x => if p.1 = x + p.2 then v p.1 else 0

/-- The weighted embedding has orthonormal columns when the weight vector has unit norm. -/
private theorem translation_embedding_conjTranspose_mul_self [DecidableEq A] (v : A → ℝ)
    (hv : ∑ x, v x ^ 2 = 1) :
    (translationEmbedding v)ᴴ * translationEmbedding v = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_prod_type_right]
    calc
      _ = ∑ g, v (x + g) ^ 2 := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (x + g)]
        · simp [Matrix.conjTranspose_apply, translationEmbedding, pow_two]
        · intro z _ hz
          simp [Matrix.conjTranspose_apply, translationEmbedding, hz]
        · simp
      _ = ∑ z, v z ^ 2 := Equiv.sum_comp (Equiv.addLeft x) (fun z => v z ^ 2)
      _ = 1 := hv
  · rw [Matrix.one_apply_ne hxy, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [Matrix.conjTranspose_apply, star_trivial, translationEmbedding]
    split_ifs with hx hy
    · exact (hxy (add_right_cancel (hx.symm.trans hy))).elim
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

/-- Multiplying a block-diagonal matrix by the weighted embedding reads one entry in
its matching block. -/
private theorem block_diagonal_mul_embedding_apply [DecidableEq A] (B : A → Matrix A A ℝ)
    (v : A → ℝ) (z g y : A) :
    (blockDiagonal B * translationEmbedding v) (z, g) y = B g z (y + g) * v (y + g) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single g]
  · rw [Finset.sum_eq_single (y + g)]
    · simp [translationEmbedding]
    · intro x _ hx
      simp [translationEmbedding, hx]
    · simp
  · intro g' _ hg'
    simp [Matrix.blockDiagonal_apply, Ne.symm hg']
  · simp

/-- The filtered translation average is the compression of the block-diagonal filtered
family by the weighted embedding. -/
private theorem translation_average_hadamard_eq_compression [DecidableEq A]
    (v : A → ℝ) (M : Matrix A A ℝ) (D : A → Matrix A A ℝ)
    (hD : ∀ j g x y, D j x y = D (j - g) (x + g) (y + g)) (j : A) :
    translationAverage v M ⊙ D j =
      (translationEmbedding v)ᴴ *
        (blockDiagonal (fun g => M ⊙ D (j - g)) * translationEmbedding v) := by
  ext x y
  rw [Matrix.hadamard_apply, translationAverage, Finset.sum_mul,
    Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (x + g)]
  · have hT : translationEmbedding v (x + g, g) x = v (x + g) := by
      simp [translationEmbedding]
    rw [Matrix.conjTranspose_apply, star_trivial, hT, block_diagonal_mul_embedding_apply,
      Matrix.hadamard_apply, ← hD j g x y]
    ring
  · intro z _ hz
    simp [Matrix.conjTranspose_apply, translationEmbedding, hz]
  · simp

omit [AddGroup A] in
/-- A uniform bound on the Euclidean operator norms of the blocks also bounds the
block-diagonal matrix. -/
private theorem block_diagonal_norm_le [DecidableEq A] (B : A → Matrix A A ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ g, ‖B g‖ ≤ C) : ‖blockDiagonal B‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro w
  change ‖(EuclideanSpace.equiv (A × A) ℝ).symm (blockDiagonal B *ᵥ w)‖ ≤ C * ‖w‖
  let slice (g : A) : EuclideanSpace ℝ A :=
    (EuclideanSpace.equiv A ℝ).symm (fun y => w (y, g))
  have hmul (z g : A) :
      (blockDiagonal B *ᵥ w) (z, g) = (B g *ᵥ slice g) z := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, blockDiagonal_apply]
    rw [Finset.sum_eq_single g]
    · simp [slice]
    · intro g' _ hg'
      simp [Ne.symm hg']
    · simp
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow]
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  change (∑ z, (blockDiagonal B *ᵥ w) (z, g) ^ 2) ≤ C ^ 2 * (∑ z, w (z, g) ^ 2)
  simp_rw [hmul]
  have hslice := (Matrix.l2_opNorm_mulVec (B g) (slice g)).trans
    (mul_le_mul_of_nonneg_right (hB g) (norm_nonneg _))
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 hslice
  simpa only [EuclideanSpace.real_norm_sq_eq, mul_pow, slice] using! hsq

/-- Filtering the weighted average by a translation-covariant family preserves a common
nonnegative bound on the filtered Euclidean operator norms. -/
theorem translation_average_hadamard_norm_le [DecidableEq A] (v : A → ℝ) (M : Matrix A A ℝ)
    (D : A → Matrix A A ℝ) (hv : ∑ x, v x ^ 2 = 1)
    (hD : ∀ j g x y, D j x y = D (j - g) (x + g) (y + g))
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ k, ‖M ⊙ D k‖ ≤ C) (j : A) :
    ‖translationAverage v M ⊙ D j‖ ≤ C := by
  let _ : Nonempty A := ⟨0⟩
  let T := translationEmbedding v
  let B := blockDiagonal (fun g => M ⊙ D (j - g))
  have hT : ‖T‖ = 1 := by
    have hs := Matrix.l2_opNorm_conjTranspose_mul_self T
    rw [translation_embedding_conjTranspose_mul_self v hv, norm_one] at hs
    nlinarith [norm_nonneg T]
  have hTs : ‖Tᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hT]
  have hB : ‖B‖ ≤ C :=
    block_diagonal_norm_le _ hC (fun g => hM (j - g))
  rw [translation_average_hadamard_eq_compression v M D hD j]
  change ‖Tᴴ * (B * T)‖ ≤ C
  calc
    _ ≤ ‖Tᴴ‖ * ‖B * T‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖B * T‖ := by rw [hTs, one_mul]
    _ ≤ ‖B‖ * ‖T‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ C := by rwa [hT, mul_one]

/-- Filtering the average by a covariant family of contractions gives another contraction. -/
theorem translation_average_hadamard_norm_le_one [DecidableEq A] (v : A → ℝ) (M : Matrix A A ℝ)
    (D : A → Matrix A A ℝ) (hv : ∑ x, v x ^ 2 = 1)
    (hD : ∀ j g x y, D j x y = D (j - g) (x + g) (y + g))
    (hM : ∀ k, ‖M ⊙ D k‖ ≤ 1) (j : A) :
    ‖translationAverage v M ⊙ D j‖ ≤ 1 :=
  translation_average_hadamard_norm_le v M D hv hD zero_le_one hM j

/-- The unfiltered average does not increase the Euclidean operator norm. -/
theorem translation_average_norm_le [DecidableEq A] (v : A → ℝ) (M : Matrix A A ℝ)
    (hv : ∑ x, v x ^ 2 = 1) : ‖translationAverage v M‖ ≤ ‖M‖ := by
  let D : A → Matrix A A ℝ := fun _ _ _ => 1
  have hD (k : A) (N : Matrix A A ℝ) : N ⊙ D k = N := by
    ext x y
    exact mul_one (N x y)
  have h := translation_average_hadamard_norm_le v M D hv (fun _ _ _ _ => rfl)
    (norm_nonneg M) (fun k => le_of_eq (congrArg norm (hD k M))) 0
  simpa only [hD] using h

end Qatlib.Concepts.AdversaryBounds.OptimizedAdv.TranslationAverage
