/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.MixedFidelity.TraceNormRankBound
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.ForMathlib.RankFactorization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert–Schmidt separation in projected certification states

[ODonnellWadhwa2025StateCertification], Lemmas 6.7 and 6.8, reduce testing to
the Hilbert–Schmidt distance after projection and trace normalization. We
prove the diagonal-block estimate with an explicit trace mismatch and the
off-diagonal estimate using twice the smaller block dimension. The matrices
are already compressed to the measured coordinates.

[arXiv:2507.06010v1](https://arxiv.org/abs/2507.06010v1)
-/

@[expose] public section

namespace Qatlib.Papers.StateCertify25

open scoped ComplexOrder Matrix.Norms.Frobenius

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Normalize a compressed matrix by the real part of its trace. -/
noncomputable def traceNormalize (A : Matrix d d ℂ) : Matrix d d ℂ :=
  ((A.trace.re)⁻¹ : ℝ) • A

/-- The squared Frobenius norm is the sum of squared entry magnitudes. -/
private theorem frobenius_sq (A : Matrix d d ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

/-- The trace of the Gram matrix is the squared Frobenius norm. -/
private theorem gram_trace_re (A : Matrix d d ℂ) :
    (A.conjTranspose * A).trace.re = ‖A‖ ^ 2 := by
  rw [frobenius_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  exact Finset.sum_comm

/-- The trace norm is bounded by the Frobenius norm times the square root of any rank cap. -/
private theorem traceNorm_le_sqrt_rank_mul_frobenius (A : Matrix d d ℂ) (r : ℕ)
    (hr : A.rank ≤ r) : A.traceNorm ≤ Real.sqrt r * ‖A‖ := by
  have hs :=
    Qatlib.Foundations.MixedFidelity.TraceNormRankBound.traceNorm_sq_le_rank_hilbertSchmidt A
  rw [gram_trace_re] at hs
  have hsq : A.traceNorm ^ 2 ≤ (Real.sqrt r * ‖A‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (sq_nonneg _))
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq

/-- A positive compressed block retains its trace-norm separation after
normalization, up to the trace mismatch. The denominator uses the reference
trace and the actual compressed dimension. -/
theorem diagonal_block_traceNorm_le_normalized_frobenius
    (A S : Matrix d d ℂ) (hA : A.PosSemidef) (ha : 0 < A.trace.re) (hs : 0 < S.trace.re) :
    (A - S).traceNorm ≤ |A.trace.re - S.trace.re| +
      S.trace.re * Real.sqrt (Fintype.card d) * ‖traceNormalize A - traceNormalize S‖ := by
  have hsplit : A - S = ((A.trace.re - S.trace.re) : ℝ) • traceNormalize A +
      S.trace.re • (traceNormalize A - traceNormalize S) := by
    simp only [traceNormalize, smul_sub, smul_smul, sub_mul, mul_inv_cancel₀ ha.ne',
      mul_inv_cancel₀ hs.ne', one_smul, sub_smul]
    abel
  have hscale (x : ℝ) (B : Matrix d d ℂ) : (x • B).traceNorm = |x| * B.traceNorm := by
    change (((x : ℂ) • B).traceNorm) = _
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hAtrace : A.traceNorm = A.trace.re := by
    simpa using congrArg Complex.re hA.traceNorm_eq_trace
  have hnorm : (traceNormalize A).traceNorm = 1 := by
    rw [traceNormalize, hscale, abs_of_pos (inv_pos.mpr ha), hAtrace, inv_mul_cancel₀ ha.ne']
  conv_lhs => rw [hsplit]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [hscale, hscale, hnorm, mul_one, abs_of_pos hs, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (traceNorm_le_sqrt_rank_mul_frobenius _ _ (Matrix.rank_le_card_width _)) hs.le) _

/-- Keep precisely the two off-diagonal blocks of a two-part partition. -/
def crossBlocks (part : d → Bool) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  fun i j => if part i = part j then 0 else A i j

omit [DecidableEq d] in
/-- The rank of a cross-block pair is at most twice the size of either side.
One direction of the cross block has row support in that side and the
transpose of the other direction has the same support restriction. -/
private theorem crossBlocks_rank_le (part : d → Bool) (A : Matrix d d ℂ) (b : Bool) :
    (crossBlocks part A).rank ≤ 2 * (Finset.univ.filter fun i => part i = b).card := by
  let s := Finset.univ.filter fun i => part i = b
  let B : Matrix d d ℂ := fun i j => if part i = b ∧ part j ≠ b then A i j else 0
  let C : Matrix d d ℂ := fun i j => if part i ≠ b ∧ part j = b then A i j else 0
  have hsplit : crossBlocks part A = B + C := by
    ext i j
    rw [Matrix.add_apply]
    cases hi : part i <;> cases hj : part j <;> cases b <;>
      simp [crossBlocks, B, C, hi, hj]
  have hB : B.rank ≤ s.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have h : part i ≠ b := by simpa [s] using hi
    funext j
    simp [Matrix.row, B, h]
  have hC : C.rank ≤ s.card := by
    rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have h : part i ≠ b := by simpa [s] using hi
    funext j
    change C j i = 0
    simp [C, h]
  rw [hsplit, two_mul]
  exact (Qatlib.Foundations.PPTMatrix.OperatorCones.rank_add_le B C).trans (add_le_add hB hC)

/-- If the reference has zero cross blocks, the full normalized Frobenius
distance detects their trace norm. The rank factor uses the smaller block dimension. -/
theorem cross_block_traceNorm_le_normalized_frobenius
    (part : d → Bool) (A S : Matrix d d ℂ) (ha : 0 < A.trace.re)
    (hS : crossBlocks part S = 0) :
    (crossBlocks part A).traceNorm ≤
      A.trace.re * Real.sqrt (↑(2 * min (Finset.univ.filter fun i => part i = true).card
        (Finset.univ.filter fun i => part i = false).card) : ℝ) *
        ‖traceNormalize A - traceNormalize S‖ := by
  let r := 2 * min (Finset.univ.filter fun i => part i = true).card
    (Finset.univ.filter fun i => part i = false).card
  change (crossBlocks part A).traceNorm ≤ A.trace.re * Real.sqrt r * _
  have hr : (crossBlocks part A).rank ≤ r := by
    dsimp [r]
    rcases le_total (Finset.univ.filter fun i => part i = true).card
        (Finset.univ.filter fun i => part i = false).card with h | h
    · rw [min_eq_left h]
      exact crossBlocks_rank_le part A true
    · rw [min_eq_right h]
      exact crossBlocks_rank_le part A false
  let B := traceNormalize A - traceNormalize S
  have hmask : crossBlocks part A = A.trace.re • crossBlocks part B := by
    ext i j
    by_cases h : part i = part j
    · simp [crossBlocks, h]
    · have hs : S i j = 0 := by
        simpa [crossBlocks, h] using congrFun (congrFun hS i) j
      simp [B, crossBlocks, h, traceNormalize, hs, Matrix.smul_apply, ha.ne']
  have hnorm : ‖crossBlocks part B‖ ≤ ‖B‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    rw [frobenius_sq, frobenius_sq]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      by_cases h : part i = part j
      · simp [crossBlocks, h]
      · simp [crossBlocks, h]
  have hscale : ‖crossBlocks part A‖ ≤ A.trace.re * ‖B‖ := by
    rw [hmask, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hnorm ha.le
  calc
    _ ≤ Real.sqrt r * ‖crossBlocks part A‖ :=
      traceNorm_le_sqrt_rank_mul_frobenius _ r hr
    _ ≤ Real.sqrt r * (A.trace.re * ‖B‖) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by dsimp [B]; ring

end Qatlib.Papers.StateCertify25
