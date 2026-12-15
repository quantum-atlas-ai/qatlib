/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Probability.Chains.MarkovChains.FlatSpectrum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Euclidean bounds for the flat discriminant

The flat discriminant of a finite row-stochastic matrix has entries
`sqrt (P x y * P y x)`. Its Euclidean operator norm is at most one.
A holding probability of at least one half at each state makes it positive semidefinite.
These are the spectral bounds in [ClaudonPiquemalMonmarche2025], SI Proposition 9
and SI Corollary 3. Both bounds also hold for reducible kernels.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.MarkovChains.ReverseKernel (flat)
open Qatlib.Foundations.MarkovChains.FlatSpectrum (flat_transpose)

namespace Qatlib.Foundations.MarkovChains.FlatSpectrum

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The real flat discriminant is Hermitian. -/
theorem flat_isHermitian (P : Matrix I I ℝ) : (flat P).IsHermitian := by
  change (flat P)ᴴ = flat P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, flat_transpose]

/-- The flat discriminant acts contractively on the Euclidean space of state amplitudes. -/
theorem norm_flat_mulVec_le (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I)
    (v : EuclideanSpace ℝ I) :
    ‖WithLp.toLp 2 (flat P *ᵥ WithLp.ofLp v)‖ ≤ ‖v‖ := by
  have hrow (x : I) :
      (flat P *ᵥ WithLp.ofLp v) x ^ 2 ≤ ∑ y, P y x * (WithLp.ofLp v y) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y => Real.sqrt (P x y)) (fun y => Real.sqrt (P y x) * WithLp.ofLp v y)
    simp_rw [← mul_assoc, ← Real.sqrt_mul (hP.1 x _), mul_pow,
      Real.sq_sqrt (hP.1 _ _), sum_row_of_mem_rowStochastic hP, one_mul] at h
    exact h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ x, (flat P *ᵥ WithLp.ofLp v) x ^ 2 ≤ ∑ x, ∑ y, P y x * (WithLp.ofLp v y) ^ 2 :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = ∑ y, (WithLp.ofLp v y) ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

/-- The Euclidean operator norm of a stochastic matrix's flat discriminant is at most one. -/
theorem flat_opNorm_le_one (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I) :
    ‖flat P‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact norm_flat_mulVec_le P hP v

/-- A real spectral value of a stochastic matrix's flat discriminant belongs to `[-1, 1]`. -/
theorem spectrum_flat_subset [Nonempty I] (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I) :
    spectrum ℝ (flat P) ⊆ Set.Icc (-1) 1 := by
  intro μ hμ
  have h := (spectrum.norm_le_norm_of_mem hμ).trans (flat_opNorm_le_one P hP)
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)

/-- Half-lazification shifts and halves the flat discriminant of a stochastic matrix. -/
theorem flat_half_lazy (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I) :
    flat ((1 / 2 : ℝ) • (1 + P)) = (1 / 2 : ℝ) • (1 + flat P) := by
  ext x y
  by_cases h : x = y
  · subst y
    have hx := hP.1 x x
    simp only [flat, Matrix.smul_apply, Matrix.add_apply, one_apply_eq, smul_eq_mul]
    rw [Real.sqrt_mul_self (show 0 ≤ (1 / 2 : ℝ) * (1 + P x x) by positivity),
      Real.sqrt_mul_self hx]
  · simp only [flat, Matrix.smul_apply, Matrix.add_apply, one_apply_ne h, one_apply_ne (Ne.symm h),
      zero_add, smul_eq_mul]
    rw [show (1 / 2 * P x y) * (1 / 2 * P y x) =
      (1 / 2 : ℝ) ^ 2 * (P x y * P y x) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Holding with probability at least one half at every state makes the flat discriminant PSD. -/
theorem flat_posSemidef_of_half_le_diag (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I)
    (hlazy : ∀ x, (1 / 2 : ℝ) ≤ P x x) : (flat P).PosSemidef := by
  let Q : Matrix I I ℝ := (2 : ℝ) • P - 1
  have hQ : Q ∈ rowStochastic ℝ I := by
    apply mem_rowStochastic_iff_sum.mpr
    constructor
    · intro x y
      by_cases h : x = y
      · subst y
        simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq]
        linarith [hlazy x]
      · simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_ne h, sub_zero]
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP.1 x y)
    · intro x
      simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP]
      norm_num [Matrix.one_apply]
  have hPQ : (1 / 2 : ℝ) • (1 + Q) = P := by
    ext x y
    simp only [Q, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [← hPQ, flat_half_lazy Q hQ]
  apply Matrix.PosSemidef.smul _ (by norm_num)
  have hHerm := flat_isHermitian Q
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_one.add hHerm, ?_⟩
  intro v
  let w : EuclideanSpace ℝ I := WithLp.toLp 2 v
  have h := norm_inner_le_norm (𝕜 := ℝ) w (Matrix.toEuclideanCLM (𝕜 := ℝ) (flat Q) w)
  rw [Real.norm_eq_abs] at h
  have hc : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (flat Q) w‖ ≤ ‖w‖ :=
    norm_flat_mulVec_le Q hQ w
  have hbound := (neg_le_neg (mul_le_mul_of_nonneg_left hc (norm_nonneg w))).trans
    (neg_le_of_abs_le h)
  rw [← real_inner_self_eq_norm_mul_norm, Matrix.inner_toEuclideanCLM] at hbound
  have hw : @inner ℝ _ _ w w = v ⬝ᵥ v := by
    simpa only [map_one, one_apply_eq_self, one_mulVec] using
      (Matrix.inner_toEuclideanCLM (1 : Matrix I I ℝ) w w)
  rw [hw] at hbound
  simpa only [star_trivial, add_mulVec, one_mulVec, dotProduct_add] using
    (neg_le_iff_add_nonneg'.mp hbound)

/-- The real spectrum of a lazy stochastic kernel's flat discriminant lies in `[0, 1]`. -/
theorem spectrum_flat_subset_of_half_le_diag [Nonempty I] (P : Matrix I I ℝ)
    (hP : P ∈ rowStochastic ℝ I) (hlazy : ∀ x, (1 / 2 : ℝ) ≤ P x x) :
    spectrum ℝ (flat P) ⊆ Set.Icc 0 1 := by
  intro μ hμ
  have h := flat_posSemidef_of_half_le_diag P hP hlazy
  refine ⟨?_, (spectrum_flat_subset P hP hμ).2⟩
  rw [h.1.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact h.eigenvalues_nonneg i

end Qatlib.Foundations.MarkovChains.FlatSpectrum
