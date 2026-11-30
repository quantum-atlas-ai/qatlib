/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix estimates for interior-point barriers

We formalize the inverse-Gram perturbation bound of [LinProg23], Lemma 7.1, and
the deterministic leverage-score and Hessian estimates used in Theorem 3.2 and
Lemmas 7.4 and 7.6. The Gram matrix is assumed positive definite when taking
its inverse as a norm. The weighted Hessian estimate takes the weight
approximations and the spectral sandwich for the weighted matrix as inputs.

See [arXiv:2311.03215v3](https://arxiv.org/abs/2311.03215v3).
-/

@[expose] public section

open Matrix WithLp
open scoped BigOperators

namespace Qatlib.Papers.LinProg23.MainResults

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- The quadratic-form norm associated with a real positive definite matrix.
The formula also gives the corresponding seminorm for a positive semidefinite matrix. -/
noncomputable def localNorm (H : Matrix d d ℝ) (x : d → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ (H *ᵥ x))

/-- The Gram quadratic form is the squared Euclidean length of the matrix image. -/
private theorem gram_form (B : Matrix n d ℝ) (z : d → ℝ) :
    z ⬝ᵥ ((Bᵀ * B) *ᵥ z) = (B *ᵥ z) ⬝ᵥ (B *ᵥ z) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

/-- Applying the transpose is contractive from Euclidean length to the
inverse-Gram norm. The residual of the least-squares projection has nonnegative
squared Euclidean length. -/
private theorem inverse_gram_form_le [DecidableEq d] (B : Matrix n d ℝ)
    (hB : (Bᵀ * B).PosDef) (v : n → ℝ) :
    (Bᵀ *ᵥ v) ⬝ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ v)) ≤ v ⬝ᵥ v := by
  let z := (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ v)
  have hz : (Bᵀ * B) *ᵥ z = Bᵀ *ᵥ v := by
    change (Bᵀ * B) *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ v)) = Bᵀ *ᵥ v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hB.isUnit),
      one_mulVec]
  have hcross : v ⬝ᵥ (B *ᵥ z) = (Bᵀ *ᵥ v) ⬝ᵥ z := by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hproj : (B *ᵥ z) ⬝ᵥ (B *ᵥ z) = (Bᵀ *ᵥ v) ⬝ᵥ z := by
    rw [← gram_form, hz, dotProduct_comm]
  have hres : 0 ≤ (v - B *ᵥ z) ⬝ᵥ (v - B *ᵥ z) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (B *ᵥ z) v, hcross, hproj] at hres
  change (Bᵀ *ᵥ v) ⬝ᵥ z ≤ v ⬝ᵥ v
  linarith

/-- [LinProg23], Lemma 7.1. A diagonal perturbation of the row vector by
factors within `ε` of one changes the transposed product by at most `ε`
times the Euclidean norm of the input, measured in the inverse-Gram norm. -/
theorem diagonal_perturbation_inverse_gram_norm_le [DecidableEq n] [DecidableEq d]
    (B : Matrix n d ℝ) (hB : (Bᵀ * B).PosDef) (v a : n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ i, |1 - a i| ≤ ε) :
    localNorm (Bᵀ * B)⁻¹ (Bᵀ *ᵥ v - Bᵀ *ᵥ (diagonal a *ᵥ v)) ≤
      ε * ‖toLp 2 v‖ := by
  rw [← mulVec_sub]
  let w := v - diagonal a *ᵥ v
  have hw : w ⬝ᵥ w ≤ ε ^ 2 * ‖toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change w i * w i ≤ ε ^ 2 * v i ^ 2
    have hi : w i = (1 - a i) * v i := by
      simp only [w, Pi.sub_apply, mulVec_diagonal]
      ring
    have hi' : (1 - a i) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs (1 - a i)]
      exact (sq_le_sq₀ (abs_nonneg _) hε).2 (ha i)
    rw [hi]
    calc
      ((1 - a i) * v i) * ((1 - a i) * v i) = (1 - a i) ^ 2 * v i ^ 2 := by ring
      _ ≤ ε ^ 2 * v i ^ 2 := mul_le_mul_of_nonneg_right hi' (sq_nonneg _)
  unfold localNorm
  apply (Real.sqrt_le_iff).2
  refine ⟨mul_nonneg hε (norm_nonneg _), ?_⟩
  rw [mul_pow]
  exact (inverse_gram_form_le B hB w).trans hw

/-- The statistical leverage scores of a full-column-rank matrix are the
diagonal entries of its column-space projection and sum to the number of columns.
This is the trace identity used in [LinProg23], Theorem 3.2 and Lemma 7.5. -/
theorem sum_leverage_scores_eq_card [DecidableEq d] (B : Matrix n d ℝ)
    (hB : (Bᵀ * B).PosDef) :
    (∑ i, (B * (Bᵀ * B)⁻¹ * Bᵀ) i i) = (Fintype.card d : ℝ) := by
  change (B * (Bᵀ * B)⁻¹ * Bᵀ).trace = _
  rw [trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hB.isUnit), trace_one]

/-- The quadratic form of a diagonally weighted Gram matrix is a weighted
sum of squared row products. -/
private theorem weighted_gram_form [DecidableEq n] (B : Matrix n d ℝ)
    (w : n → ℝ) (x : d → ℝ) :
    x ⬝ᵥ ((Bᵀ * diagonal w * B) *ᵥ x) = ∑ i, w i * (B *ᵥ x) i ^ 2 := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mulVec_diagonal]
  ring

/-- The Hessian approximation step of [LinProg23], Lemmas 7.4 and 7.6.
An `ε/3` spectral approximation to the Gram form with row weights accurate
to `1 ± ε/3` relative to the exact weights gives an `ε` spectral
approximation to the original weighted Gram form. -/
theorem weighted_gram_spectral_sandwich [DecidableEq n]
    (B : Matrix n d ℝ) (w w' : n → ℝ) (C : Matrix m d ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hweights : ∀ i, (1 - ε / 3) * w i ≤ w' i ∧ w' i ≤ (1 + ε / 3) * w i)
    (hsketch : ∀ x : d → ℝ,
      (1 - ε / 3) * (x ⬝ᵥ ((Cᵀ * C) *ᵥ x)) ≤ x ⬝ᵥ ((Bᵀ * diagonal w' * B) *ᵥ x) ∧
        x ⬝ᵥ ((Bᵀ * diagonal w' * B) *ᵥ x) ≤ (1 + ε / 3) * (x ⬝ᵥ ((Cᵀ * C) *ᵥ x))) :
    ∀ x : d → ℝ,
      (1 - ε) * (x ⬝ᵥ ((Cᵀ * C) *ᵥ x)) ≤ x ⬝ᵥ ((Bᵀ * diagonal w * B) *ᵥ x) ∧
        x ⬝ᵥ ((Bᵀ * diagonal w * B) *ᵥ x) ≤ (1 + ε) * (x ⬝ᵥ ((Cᵀ * C) *ᵥ x)) := by
  intro x
  have hlower : 0 < 1 - ε / 3 := by linarith
  have hupper : 0 < 1 + ε / 3 := by linarith
  have hq : 0 ≤ x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := by
    rw [gram_form]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hwl : (1 - ε / 3) * (x ⬝ᵥ ((Bᵀ * diagonal w * B) *ᵥ x)) ≤
      x ⬝ᵥ ((Bᵀ * diagonal w' * B) *ᵥ x) := by
    rw [weighted_gram_form, weighted_gram_form, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hweights i).1 (sq_nonneg _)
  have hwu : x ⬝ᵥ ((Bᵀ * diagonal w' * B) *ᵥ x) ≤
      (1 + ε / 3) * (x ⬝ᵥ ((Bᵀ * diagonal w * B) *ᵥ x)) := by
    rw [weighted_gram_form, weighted_gram_form, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hweights i).2 (sq_nonneg _)
  have hl : (1 + ε / 3) * (1 - ε) ≤ 1 - ε / 3 := by nlinarith
  have hu : 1 + ε / 3 ≤ (1 - ε / 3) * (1 + ε) := by
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hε₁)]
  constructor
  · apply (mul_le_mul_iff_of_pos_left hupper).mp
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl hq).trans ((hsketch x).1.trans hwu)
  · apply (mul_le_mul_iff_of_pos_left hlower).mp
    rw [← mul_assoc]
    exact hwl.trans ((hsketch x).2.trans (mul_le_mul_of_nonneg_right hu hq))

end Qatlib.Papers.LinProg23.MainResults
