/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-!
# Absolute coefficient mass for positive powers

[ChakrabortyGilyenJeffery2018], proof of Corollary 55
([arXiv:1804.01973v2, p. 56](https://arxiv.org/pdf/1804.01973v2#page=56)).
The signed generalized binomial coefficients telescope by Pascal's identity.
Their finite absolute sums are bounded by two, which also bounds the infinite
coefficient mass at the paper's radius `r + δ = 1`.
-/

@[expose] public section

namespace Qatlib.Papers.BlockEncMatPw18.MainResults

/-- The Taylor coefficient of the positive power, evaluated at the shift `-1`. -/
noncomputable def signedBinomial (c : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k * Ring.choose c k

/-- The signed coefficients obey a first-order recurrence. -/
theorem signed_binomial_succ (c : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * signedBinomial c (k + 1) = ((k : ℝ) - c) * signedBinomial c k := by
  have h := Ring.choose_smul_choose c (n := k + 1) (k := k) (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    show k + 1 - k = 1 by omega, Ring.choose_one_right] at h
  unfold signedBinomial
  rw [pow_succ]
  calc
    _ = ((-1 : ℝ) ^ k * -1) * (((k : ℝ) + 1) * Ring.choose c (k + 1)) := by ring
    _ = _ := by rw [h]; ring

/-- Every positive-index signed coefficient is nonpositive for `0 ≤ c ≤ 1`. -/
theorem signed_binomial_nonpos {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (k : ℕ) :
    signedBinomial c (k + 1) ≤ 0 := by
  induction k with
  | zero => simpa [signedBinomial, Ring.choose_one_right] using neg_nonpos.mpr hc₀
  | succ k ih =>
    apply nonpos_of_mul_nonpos_left _ (show 0 < ((k + 1 : ℕ) : ℝ) + 1 by positivity)
    rw [mul_comm, signed_binomial_succ]
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_left 1 k)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hc₁.trans hk)) ih

/-- Signed coefficients of a nonpositive power are nonnegative. -/
theorem signed_binomial_nonneg {c : ℝ} (hc : c ≤ 0) (k : ℕ) : 0 ≤ signedBinomial c k := by
  induction k with
  | zero => simp [signedBinomial]
  | succ k ih =>
    apply nonneg_of_mul_nonneg_left _ (show 0 < (k : ℝ) + 1 by positivity)
    rw [mul_comm, signed_binomial_succ]
    exact mul_nonneg (sub_nonneg.mpr (hc.trans (Nat.cast_nonneg k))) ih

/-- Pascal's identity gives an exact expression for every finite alternating sum. -/
theorem sum_signed_binomial (c : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), signedBinomial c k = signedBinomial (c - 1) m := by
  induction m with
  | zero => simp [signedBinomial]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Ring.choose_succ_succ (c - 1) m
    rw [sub_add_cancel] at h
    simp only [signedBinomial, h, pow_succ]
    ring

private theorem abs_signed_binomial (c : ℝ) (k : ℕ) :
    |signedBinomial c k| = |Ring.choose c k| := by
  simp [signedBinomial, abs_mul, abs_pow]

/-- A partial absolute sum is exactly two minus a nonnegative remainder. -/
theorem sum_abs_binomial {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), |Ring.choose c k| = 2 - signedBinomial (c - 1) m := by
  have habs (k : ℕ) : |Ring.choose c (k + 1)| = -signedBinomial c (k + 1) := by
    rw [← abs_signed_binomial, abs_of_nonpos (signed_binomial_nonpos hc₀ hc₁ k)]
  have h := sum_signed_binomial c m
  rw [Finset.sum_range_succ', show signedBinomial c 0 = 1 by simp [signedBinomial]] at h
  rw [Finset.sum_range_succ', show |Ring.choose c 0| = 1 by simp, Finset.sum_congr rfl
    (fun k _ => habs k), Finset.sum_neg_distrib]
  linarith

/-- Corollary 55's scalar coefficient majorant `B = 2`. -/
theorem summable_abs_binomial_and_tsum_le_two {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (Summable fun k => |Ring.choose c k|) ∧ (∑' k, |Ring.choose c k|) ≤ 2 := by
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, |Ring.choose c k| ≤ 2 := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_abs_binomial hc₀ hc₁ n]
      exact sub_le_self _ (signed_binomial_nonneg (sub_nonpos.mpr hc₁) n)
  exact ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) hsum,
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hsum⟩

end Qatlib.Papers.BlockEncMatPw18.MainResults
