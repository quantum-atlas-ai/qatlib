/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Poisson lower tail for the lowering process

In [ChildsLi2016], Lemma 7, a
Poisson variable of mean `2N` lies strictly below `N` with probability at
most `1/64` for `N ≥ 7`. The proof bounds the exponential series after
tilting by `1/2` and checks the small cutoffs using a rational lower bound
on `exp 1`. The estimate concerns the Poisson weights of the lowering
process and leaves their identification with the quantum evolution open.
See the [fixed preprint](https://arxiv.org/abs/1611.05543v3).
-/

@[expose] public section

open scoped BigOperators Nat

namespace Qatlib.Papers.SparseMarkov16.MainResults.PoissonTail

/-- For nonnegative mean `t`, the total Poisson mass at integers strictly below `N`. -/
noncomputable def lowerTail (N : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑ m ∈ Finset.range N, t ^ m / (m ! : ℝ)

/-- A finite sum of terms of the exponential series is bounded by its full sum. -/
private theorem exp_partial_sum_le {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    (∑ m ∈ Finset.range N, t ^ m / (m ! : ℝ)) ≤ Real.exp t := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable t).sum_le_tsum _ (fun _ _ => by positivity)

/-- Tilting the exponential series bounds the lower tail at mean `2N` by `(2/e)^N / 2`. -/
private theorem lower_tail_twice_le (N : ℕ) :
    lowerTail N (2 * N) ≤ (2 / Real.exp 1) ^ N / 2 := by
  have hsum : (∑ m ∈ Finset.range N, (2 * (N : ℝ)) ^ m / (m ! : ℝ)) ≤
      (2 : ℝ) ^ N / 2 * Real.exp N := by
    calc
      _ ≤ ∑ m ∈ Finset.range N, ((2 : ℝ) ^ N / 2) * ((N : ℝ) ^ m / (m ! : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [mul_pow, mul_div_assoc]
        have hp : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ N / 2 := by
          apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
          rw [← pow_succ]
          exact pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hm)
        exact mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (exp_partial_sum_le (Nat.cast_nonneg N) N)
          (by positivity)
  unfold lowerTail
  calc
    _ ≤ Real.exp (-(2 * (N : ℝ))) * ((2 : ℝ) ^ N / 2 * Real.exp N) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)
    _ = (2 / Real.exp 1) ^ N / 2 := by
      rw [show -(2 * (N : ℝ)) = -(N : ℝ) + -(N : ℝ) by ring, Real.exp_add,
        Real.exp_neg, div_pow, ← Real.exp_nat_mul, mul_one]
      field_simp [Real.exp_ne_zero]

/-- The first six terms of the exponential series certify a rational lower bound for `e`. -/
private theorem rational_le_exp_one : (271 / 100 : ℝ) ≤ Real.exp 1 := by
  refine le_trans ?_ (exp_partial_sum_le (t := 1) (by norm_num) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The lower tail at mean `2N` is at most `1/64` for `N ≥ 7` (Lemma 7, equation (239)). -/
theorem lower_tail_twice_le_one_div_sixtyfour {N : ℕ} (hN : 7 ≤ N) :
    lowerTail N (2 * N) ≤ 1 / 64 := by
  by_cases hlarge : 13 ≤ N
  · have hratio : 2 / Real.exp 1 ≤ (3 / 4 : ℝ) := by
      apply (div_le_iff₀ (Real.exp_pos _)).2
      linarith [rational_le_exp_one]
    calc
      _ ≤ (2 / Real.exp 1) ^ N / 2 := lower_tail_twice_le N
      _ ≤ (3 / 4 : ℝ) ^ N / 2 := by gcongr
      _ ≤ (3 / 4 : ℝ) ^ 13 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlarge)
          (by norm_num)
      _ ≤ _ := by norm_num
  · have hsmall : N ≤ 12 := by omega
    unfold lowerTail
    rw [Real.exp_neg, show 2 * (N : ℝ) = ↑(2 * N) * 1 by push_cast; ring,
      Real.exp_nat_mul]
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) rational_le_exp_one _) (by norm_num))
    interval_cases N <;> norm_num [Finset.sum_range_succ, Nat.factorial]

end Qatlib.Papers.SparseMarkov16.MainResults.PoissonTail
