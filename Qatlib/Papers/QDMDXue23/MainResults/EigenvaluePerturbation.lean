/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conditioning and localization of the projected DMD spectrum

For the projected DMD operator of [QDMDXue23] ([DOI](https://doi.org/10.34133/icomputing.0045)),
unit eigenvectors with small off-diagonal Gram entries control the Euclidean operator norm
condition number (Lemma 7). The same uniform constant bounds the distance from every sampled
eigenvalue to the exact spectrum (Lemma 3). This is a one-sided localization theorem. It does
not assign distinct exact eigenvalues to sampled eigenvalues or analyze the sampling procedure.
-/

public section

namespace Qatlib.Papers.QDMDXue23

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The spectral norm of the centered Gram matrix is bounded by the maximum overlap times
the number of off-diagonal entries in a row. -/
private theorem gram_sub_one_norm_le (W : Matrix ι ι ℂ) {β : ℝ}
    (hdiag : ∀ i, (Wᴴ * W) i i = 1) (hoff : ∀ i j, i ≠ j → ‖(Wᴴ * W) i j‖ ≤ β) :
    ‖Wᴴ * W - 1‖ ≤ β * ((Fintype.card ι : ℝ) - 1) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hδ : 0 ≤ β * ((Fintype.card ι : ℝ) - 1) := by
    by_cases hc : Fintype.card ι = 1
    · simp [hc]
    · obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (lt_of_le_of_ne hcard (Ne.symm hc))
      exact mul_nonneg ((norm_nonneg _).trans (hoff i j hij)) (sub_nonneg.mpr (by exact_mod_cast hcard))
  have hself : IsSelfAdjoint (Wᴴ * W - 1) :=
    (isHermitian_conjTranspose_mul_self W).sub isHermitian_one
  rw [← hself.toReal_spectralRadius_complex_eq_norm]
  apply ENNReal.toReal_le_of_le_ofReal hδ
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  have heig : Module.End.HasEigenvalue (toLin' (Wᴴ * W - 1)) μ :=
    Module.End.HasEigenvalue.of_mem_spectrum (by simpa only [Matrix.spectrum_toLin'] using hμ)
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  rw [mem_closedBall_iff_norm'] at hi
  rw [Matrix.sub_apply, hdiag, one_apply_eq, sub_self, zero_sub, norm_neg] at hi
  apply ENNReal.le_ofReal_iff_toReal_le (by simp) hδ |>.2
  exact hi.trans <| calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, β := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simpa [Matrix.sub_apply, one_apply_ne hij] using hoff i j hij
    _ = β * ((Fintype.card ι : ℝ) - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Nat.cast_sub hcard, Nat.cast_one, mul_comm]

/-- A square matrix with unit columns and pairwise absolute overlaps bounded by `β` is
invertible if `β(r - 1) < 1`. Its spectral condition number is at most `√r / (1 - β(r - 1))`,
where `r` is the number of columns. -/
theorem condition_number_le_of_gram_overlap (W : Matrix ι ι ℂ) {β : ℝ}
    (hdiag : ∀ i, (Wᴴ * W) i i = 1) (hoff : ∀ i j, i ≠ j → ‖(Wᴴ * W) i j‖ ≤ β)
    (hβ : β * ((Fintype.card ι : ℝ) - 1) < 1) :
    IsUnit W ∧ ‖W‖ * ‖W⁻¹‖ ≤ Real.sqrt (Fintype.card ι) / (1 - β * (Fintype.card ι - 1)) := by
  let G := Wᴴ * W
  let δ := β * ((Fintype.card ι : ℝ) - 1)
  have hG := gram_sub_one_norm_le W hdiag hoff
  change ‖G - 1‖ ≤ δ at hG
  have hd : 0 < 1 - δ := sub_pos.mpr hβ
  have hgunit : IsUnit G := by
    have h : ‖-(G - 1)‖ < 1 := by rw [norm_neg]; exact hG.trans_lt hβ
    simpa using isUnit_one_sub_of_norm_lt_one h
  have hwunit : IsUnit W := isUnit_of_mul_isUnit_right hgunit
  refine ⟨hwunit, (le_div_iff₀ hd).2 ?_⟩
  have hupper : ‖W‖ ^ 2 ≤ 1 + δ := calc
    ‖W‖ ^ 2 = ‖G‖ := by rw [pow_two, l2_opNorm_conjTranspose_mul_self]
    _ = ‖1 + (G - 1)‖ := by
      congr 1
      abel
    _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖G - 1‖ := norm_add_le _ _
    _ = 1 + ‖G - 1‖ := by rw [norm_one]
    _ ≤ 1 + δ := add_le_add_right hG 1
  have hinv : G⁻¹ = W⁻¹ * (W⁻¹)ᴴ := by
    rw [conjTranspose_nonsing_inv]
    exact Matrix.mul_inv_rev Wᴴ W
  have hsq : ‖G⁻¹‖ = ‖W⁻¹‖ ^ 2 := by
    calc
      ‖G⁻¹‖ = ‖(W⁻¹)ᴴᴴ * (W⁻¹)ᴴ‖ := by rw [hinv, conjTranspose_conjTranspose]
      _ = ‖W⁻¹‖ ^ 2 := by rw [l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose, pow_two]
  have hid : G⁻¹ = 1 - G⁻¹ * (G - 1) := by
    rw [mul_sub, nonsing_inv_mul G ((isUnit_iff_isUnit_det G).mp hgunit), mul_one, sub_sub_cancel]
  have hlower : ‖W⁻¹‖ ^ 2 * (1 - δ) ≤ 1 := by
    have h := calc
      ‖G⁻¹‖ = ‖1 - G⁻¹ * (G - 1)‖ := congrArg norm hid
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖G⁻¹ * (G - 1)‖ := norm_sub_le _ _
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖G⁻¹‖ * ‖G - 1‖ :=
        add_le_add_right (norm_mul_le _ _) _
      _ = 1 + ‖G⁻¹‖ * ‖G - 1‖ := by rw [norm_one]
      _ ≤ 1 + ‖G⁻¹‖ * δ := add_le_add_right (mul_le_mul_of_nonneg_left hG (norm_nonneg _)) 1
    rw [hsq] at h
    linarith
  apply Real.le_sqrt_of_sq_le
  calc
    _ = (‖W‖ ^ 2 * (1 - δ)) * (‖W⁻¹‖ ^ 2 * (1 - δ)) := by ring
    _ ≤ (1 + δ) * (1 - δ) := by
      exact (mul_le_of_le_one_right (by positivity) hlower).trans
        (mul_le_mul_of_nonneg_right hupper hd.le)
    _ ≤ 1 := by nlinarith [sq_nonneg δ]
    _ ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)

/-- Bauer–Fike localization for the projected DMD matrix under an overlap bound on its
unit eigenvectors. Every sampled eigenvalue is within the stated spectral-norm error budget
of some exact eigenvalue, with a constant uniform over the sampled spectrum. -/
theorem exists_eigenvalue_dist_le_of_gram_overlap (A B W : Matrix ι ι ℂ) (eig : ι → ℂ) {β : ℝ}
    (hdiag : ∀ i, (Wᴴ * W) i i = 1) (hoff : ∀ i j, i ≠ j → ‖(Wᴴ * W) i j‖ ≤ β)
    (hβ : β * ((Fintype.card ι : ℝ) - 1) < 1) (hAW : A * W = W * diagonal eig) :
    ∀ μ ∈ spectrum ℂ B, ∃ i, ‖μ - eig i‖ ≤
      (Real.sqrt (Fintype.card ι) / (1 - β * (Fintype.card ι - 1))) * ‖B - A‖ := by
  obtain ⟨hw, hk⟩ := condition_number_le_of_gram_overlap W hdiag hoff hβ
  have hd := (isUnit_iff_isUnit_det W).mp hw
  intro μ hμ
  let T := W⁻¹ * (B - A) * W
  have hT : ‖T‖ ≤ (‖W‖ * ‖W⁻¹‖) * ‖B - A‖ := by
    dsimp [T]
    calc
      _ ≤ (‖W⁻¹‖ * ‖B - A‖) * ‖W‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = _ := by ring
  suffices ∃ i, ‖μ - eig i‖ ≤ ‖T‖ by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.trans (hT.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))⟩
  by_contra! hfar
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j ↦ ‖μ - eig j‖) Finset.univ_nonempty
  have hmin : 0 < ‖μ - eig i‖ := (norm_nonneg T).trans_lt (hfar i)
  let D := diagonal fun j ↦ μ - eig j
  let R := diagonal fun j ↦ (μ - eig j)⁻¹
  have hDR : D * R = 1 := by
    simp only [D, R, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (norm_pos_iff.mp (hmin.trans_le (hi j (Finset.mem_univ j))))
  have hR : ‖R‖ ≤ ‖μ - eig i‖⁻¹ := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    rw [norm_inv]
    exact inv_anti₀ hmin (hi j (Finset.mem_univ j))
  have hRT : ‖R * T‖ < 1 := calc
    _ ≤ ‖μ - eig i‖⁻¹ * ‖T‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    _ < 1 := by rw [inv_mul_lt_iff₀ hmin, mul_one]; exact hfar i
  have hunit : IsUnit (D - T) := by
    have hf : D * (1 - R * T) = D - T := by rw [mul_sub, mul_one, ← mul_assoc, hDR, one_mul]
    rw [← hf]
    exact (isUnit_iff_exists_inv.mpr ⟨R, hDR⟩).mul (isUnit_one_sub_of_norm_lt_one hRT)
  apply (spectrum.mem_iff.mp hμ)
  have hconj : W * (D - T) * W⁻¹ = algebraMap ℂ (Matrix ι ι ℂ) μ - B := by
    have hD : D = algebraMap ℂ (Matrix ι ι ℂ) μ - diagonal eig := by
      simp [D, Matrix.algebraMap_eq_diagonal, diagonal_sub]
    rw [mul_sub, sub_mul, hD, mul_sub, sub_mul]
    have hscalar : W * algebraMap ℂ (Matrix ι ι ℂ) μ * W⁻¹ =
        algebraMap ℂ (Matrix ι ι ℂ) μ := by
      rw [← Algebra.commutes, mul_assoc, mul_nonsing_inv W hd, mul_one]
    rw [hscalar, ← hAW, mul_assoc, mul_nonsing_inv W hd, mul_one]
    have hWT : W * T * W⁻¹ = B - A := by
      dsimp [T]
      rw [← mul_assoc W (W⁻¹ * (B - A)) W, ← mul_assoc W W⁻¹ (B - A),
        mul_nonsing_inv W hd, one_mul,
        mul_assoc (B - A), mul_nonsing_inv W hd, mul_one]
    rw [hWT]
    abel
  rw [← hconj]
  exact (hw.mul hunit).mul ((isUnit_iff_isUnit_det W⁻¹).2 (isUnit_nonsing_inv_det W hd))

end Qatlib.Papers.QDMDXue23
