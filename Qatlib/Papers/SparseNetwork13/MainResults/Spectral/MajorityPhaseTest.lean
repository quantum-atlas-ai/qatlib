/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Majority amplification for phase discrimination

[Wang2017Networks], [fixed preprint](https://arxiv.org/pdf/1311.1851v10),
Lemma 14 repeats a phase estimate and uses the median. If the individual
phase estimates have independent error indicators of probability `q`,
the median of `2*m+1` trials can be wrong only in the upper half of the
binomial distribution. At `q ≤ 1/3` that binomial tail decays geometrically.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.SparseNetwork13

/-- Probability mass of a wrong majority for `2*m+1` independent Bernoulli errors. -/
noncomputable def phaseMajorityFailure (m : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * m + 2),
    if m + 1 ≤ j then ((2 * m + 1).choose j : ℝ) * q ^ j * (1 - q) ^ (2 * m + 1 - j)
    else 0

/-- Repeating an estimate of failure probability at most one third gives a geometric bound. -/
theorem phase_majority_failure_le (m : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 3) :
    phaseMajorityFailure m q ≤ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ m := by
  have hbase : 0 ≤ 1 - q := by linarith
  have hmass := calc
    (2 : ℝ) ^ (m + 1) * phaseMajorityFailure m q
        ≤ ∑ j ∈ Finset.range (2 * m + 2),
            (2 * q) ^ j * (1 - q) ^ (2 * m + 1 - j) * ((2 * m + 1).choose j : ℝ) := by
          rw [phaseMajorityFailure, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          split_ifs with hj
          · rw [mul_pow]
            calc
              _ ≤ (2 : ℝ) ^ j * (((2 * m + 1).choose j : ℝ) * q ^ j *
                  (1 - q) ^ (2 * m + 1 - j)) := by
                exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
                    (pow_nonneg hbase _))
              _ = _ := by ring
          · rw [mul_zero]
            exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) h0) _)
              (pow_nonneg hbase _)) (Nat.cast_nonneg _)
    _ = (2 * q + (1 - q)) ^ (2 * m + 1) := (add_pow _ _ _).symm
    _ ≤ (4 / 3 : ℝ) ^ (2 * m + 1) := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = (2 : ℝ) ^ (m + 1) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ m) := by
      rw [pow_succ (4 / 3 : ℝ), pow_mul, pow_succ (2 : ℝ)]
      norm_num
      rw [show (16 / 9 : ℝ) = 2 * (8 / 9) by norm_num, mul_pow]
      ring
  exact le_of_mul_le_mul_left hmass (pow_pos (by norm_num) _)

end Qatlib.Papers.SparseNetwork13
