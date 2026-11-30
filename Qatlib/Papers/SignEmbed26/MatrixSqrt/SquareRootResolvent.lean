/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SignEmbed26.MatrixSqrt.SourceSqrtEmbedding
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic

/-!
# Resolvents of the square-root embedding

The block resolvent of `K(A) = [0, A; I, 0]` reduces to the inverse of `A + t² I`.
This gives the imaginary-axis exclusion in [WangLiu2026SignEmbedding], Theorem 8.2,
and the exact formulas of Lemma 8.3 and Corollary 8.4
([arXiv v2](https://arxiv.org/html/2604.25333v2#S8.SS1)).
The holomorphic matrix sign and the quadrature approximation are outside this module.
-/

public section

namespace Qatlib.Papers.SignEmbed26.MatrixSqrt

open Matrix Qatlib.Papers.SignEmbed26.MatrixSqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- The shift of the square-root embedding has the same scalar on both diagonal blocks. -/
private theorem sqrt_augmented_sub_scalar (A : Matrix n n ℂ) (z : ℂ) :
    sqrtAugmented A - z • 1 = fromBlocks (-z • 1) A 1 (-z • 1) := by
  ext (i | i) (j | j) <;> simp [sqrtAugmented, Matrix.one_apply]

/-- The imaginary shift of the embedding is invertible whenever the corresponding positive
shift of `A` is invertible. Its inverse has the four blocks of Equation (8.9).
Applying the result to `-t` gives the opposite shift. -/
theorem sqrt_embedding_resolvent (A : Matrix n n ℂ) (t : ℝ)
    (hA : IsUnit (A + ((t : ℂ) ^ 2) • (1 : Matrix n n ℂ))) :
    IsUnit (sqrtAugmented A - ((t : ℂ) * Complex.I) • 1) ∧
      (sqrtAugmented A - ((t : ℂ) * Complex.I) • 1)⁻¹ =
        fromBlocks
          (((t : ℂ) * Complex.I) • (A + ((t : ℂ) ^ 2) • 1)⁻¹)
          (A * (A + ((t : ℂ) ^ 2) • 1)⁻¹)
          ((A + ((t : ℂ) ^ 2) • 1)⁻¹)
          (((t : ℂ) * Complex.I) • (A + ((t : ℂ) ^ 2) • 1)⁻¹) := by
  let z : ℂ := (t : ℂ) * Complex.I
  let D := A + ((t : ℂ) ^ 2) • (1 : Matrix n n ℂ)
  have hscalar : z * z = -(t : ℂ) ^ 2 := by
    calc
      z * z = (t : ℂ) ^ 2 * Complex.I ^ 2 := by dsimp [z]; ring
      _ = -(t : ℂ) ^ 2 := by simp
  have hdiag : A * D⁻¹ + ((t : ℂ) ^ 2) • D⁻¹ = 1 := by
    simpa [D, Matrix.add_mul, Matrix.smul_mul] using
      mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hA)
  have hright : (sqrtAugmented A - z • 1) *
      fromBlocks (z • D⁻¹) (A * D⁻¹) D⁻¹ (z • D⁻¹) = 1 := by
    rw [sqrt_augmented_sub_scalar, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscalar, add_comm] using hdiag
    · simp
    · simp
    · simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscalar] using hdiag
  exact ⟨isUnit_iff_exists_inv.mpr ⟨_, hright⟩, inv_eq_right_inv hright⟩

/-- If the spectrum of `A` avoids the closed negative real ray, the square-root embedding
has no spectrum on the imaginary axis. -/
theorem sqrt_embedding_imaginary_axis_excluded (A : Matrix n n ℂ)
    (hA : ∀ x : ℝ, x ≤ 0 → (x : ℂ) ∉ spectrum ℂ A) :
    ∀ t : ℝ, (t : ℂ) * Complex.I ∉ spectrum ℂ (sqrtAugmented A) := by
  intro t
  have h := hA (-(t ^ 2)) (neg_nonpos.mpr (sq_nonneg t))
  rw [spectrum.notMem_iff] at h ⊢
  have hshift : IsUnit (A + ((t : ℂ) ^ 2) • (1 : Matrix n n ℂ)) := by
    convert h.neg using 1
    simp [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm]
  convert (sqrt_embedding_resolvent A t hshift).1.neg using 1
  simp [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm]

/-- Adding the two imaginary resolvents cancels the diagonal terms. The off-diagonal blocks
give the inverse-square-root and square-root quadrature terms in Equations (8.10)–(8.11). -/
theorem sqrt_embedding_symmetrized_blocks (A : Matrix n n ℂ) (t : ℝ)
    (hA : IsUnit (A + ((t : ℂ) ^ 2) • (1 : Matrix n n ℂ))) :
    let S := (sqrtAugmented A - ((t : ℂ) * Complex.I) • 1)⁻¹ +
      (sqrtAugmented A + ((t : ℂ) * Complex.I) • 1)⁻¹
    toBlocks₂₁ S = (2 : ℂ) • (A + ((t : ℂ) ^ 2) • 1)⁻¹ ∧
    toBlocks₁₂ S = (2 : ℂ) • (A * (A + ((t : ℂ) ^ 2) • 1)⁻¹) := by
  have hminus := (sqrt_embedding_resolvent A t hA).2
  have hplus := (sqrt_embedding_resolvent A (-t) (by simpa using hA)).2
  simp only [Complex.ofReal_neg, neg_sq, neg_mul, neg_smul, sub_neg_eq_add] at hplus
  dsimp
  simp [hminus, hplus, fromBlocks_add, two_smul]

end Qatlib.Papers.SignEmbed26.MatrixSqrt
