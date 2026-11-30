/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinProg23.MainResults.BarrierEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preconditioned matrix-vector estimates

These are the covariance and reconstruction bounds in the proof of
[LinProg23], Theorem 5.1. The rows of a preconditioned matrix define a
uniform finite distribution. The covariance estimate uses the upper
spectral bound, while reconstruction uses the lower spectral bound on
the original Gram matrix relative to the preconditioner. The bounds
apply once the preconditioner and the Euclidean mean estimate are available.

See [arXiv:2311.03215v3](https://arxiv.org/abs/2311.03215v3).
-/

@[expose] public section

open Matrix WithLp
open scoped BigOperators

namespace Qatlib.Papers.LinProg23.MainResults

variable {n d : Type*} [Fintype n] [Fintype d]

/-- The covariance matrix of a uniformly selected row of a real matrix of
samples, expressed as the second moment minus the outer product of the mean. -/
noncomputable def uniformRowCovariance (X : Matrix n d ℝ) : Matrix d d ℝ :=
  of fun j k ↦
    (∑ i, X i j * X i k) / Fintype.card n -
      ((∑ i, X i j) / Fintype.card n) * ((∑ i, X i k) / Fintype.card n)

/-- The trace bound in [LinProg23], Theorem 5.1. If the Gram form of the
preconditioned matrix is bounded above by `κ` times squared Euclidean length, the covariance of
a uniformly drawn row scaled by the row count and its entry of `v` has trace
at most `κ · n · d · α²`, for any common bound `α` on the entries of `v`.
The dimension factor comes from testing the upper spectral bound on each basis vector. -/
theorem preconditioned_row_covariance_trace_le [Nonempty n] [DecidableEq d]
    (C : Matrix n d ℝ) (v : n → ℝ) {κ α : ℝ}
    (hα : 0 ≤ α) (hv : ∀ i, |v i| ≤ α)
    (hC : ∀ x : d → ℝ, x ⬝ᵥ ((Cᵀ * C) *ᵥ x) ≤ κ * (x ⬝ᵥ x)) :
    (uniformRowCovariance (of fun i j ↦ (Fintype.card n : ℝ) * v i * C i j)).trace ≤
      κ * Fintype.card n * Fintype.card d * α ^ 2 := by
  have hn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Matrix.trace]
  calc
    _ ≤ ∑ _ : d, κ * Fintype.card n * α ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      change
        (∑ i, ((Fintype.card n : ℝ) * v i * C i j) *
          ((Fintype.card n : ℝ) * v i * C i j)) / Fintype.card n -
          ((∑ i, (Fintype.card n : ℝ) * v i * C i j) / Fintype.card n) *
          ((∑ i, (Fintype.card n : ℝ) * v i * C i j) / Fintype.card n) ≤ _
      apply (sub_le_self _ (mul_self_nonneg _)).trans
      apply (div_le_iff₀ hn).2
      have hsum : (∑ i, C i j * C i j) ≤ κ := by
        simpa [Matrix.mulVec_single_one, Matrix.mul_apply] using hC (Pi.single j 1)
      calc
        _ ≤ ∑ i, ((Fintype.card n : ℝ) ^ 2 * α ^ 2) * (C i j * C i j) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hvi : v i ^ 2 ≤ α ^ 2 := by
            rw [← sq_abs (v i)]
            exact (sq_le_sq₀ (abs_nonneg _) hα).2 (hv i)
          calc
            _ = ((Fintype.card n : ℝ) ^ 2 * v i ^ 2) * (C i j * C i j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hvi (sq_nonneg _)) (mul_self_nonneg _)
        _ ≤ ((Fintype.card n : ℝ) ^ 2 * α ^ 2) * κ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The reconstruction bound in [LinProg23], Theorem 5.1. If the Gram
form dominates the squared norm after applying the reconstruction factor
`R`, up to a factor `κ`, then applying `Rᵀ` to a Euclidean error amplifies
its inverse-Gram norm by at most `√κ`. -/
theorem reconstruction_inverse_gram_norm_le [DecidableEq d]
    (W : Matrix d d ℝ) (hW : W.PosDef) (R : Matrix d d ℝ) (e : d → ℝ)
    {κ : ℝ} (hκ : 0 < κ) (hlower : ∀ x : d → ℝ,
      (R *ᵥ x) ⬝ᵥ (R *ᵥ x) ≤ κ * (x ⬝ᵥ (W *ᵥ x))) :
    localNorm W⁻¹ (Rᵀ *ᵥ e) ≤ Real.sqrt κ * ‖toLp 2 e‖ := by
  let y := Rᵀ *ᵥ e
  let p := W⁻¹ *ᵥ y
  let t := R *ᵥ p
  have hp : W *ᵥ p = y := by
    change W *ᵥ (W⁻¹ *ᵥ y) = y
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hW.isUnit),
      one_mulVec]
  have he : e ⬝ᵥ t = y ⬝ᵥ p := by
    change e ⬝ᵥ (R *ᵥ p) = (Rᵀ *ᵥ e) ⬝ᵥ p
    rw [dotProduct_mulVec, mulVec_transpose]
  have ht := hlower p
  rw [hp, dotProduct_comm p y] at ht
  have hsq : 0 ≤ (κ • e - t) ⬝ᵥ (κ • e - t) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm t (κ • e)] at hsq
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, he] at hsq
  have hbound : y ⬝ᵥ p ≤ κ * (e ⬝ᵥ e) := by
    apply (mul_le_mul_iff_right₀ hκ).mp
    nlinarith only [hsq, ht]
  unfold localNorm
  apply (Real.sqrt_le_iff).2
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt hκ.le, EuclideanSpace.real_norm_sq_eq]
  simpa only [dotProduct, pow_two] using hbound

end Qatlib.Papers.LinProg23.MainResults
