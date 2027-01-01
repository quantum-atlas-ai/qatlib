/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Contribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform-scale lower estimates for slowly decaying priors

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

theorem nonnegative (k : ℝ) (hn : 1 ≤ n) : 0 ≤ T k n := total_nonneg (law hn k)

theorem rank_floor (hk : k < 0) {i : ℕ} (hi : i < n) :
    (n:ℝ)^k ≤ ((i:ℝ)+1)^k := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hk.le
  exact_mod_cast Nat.succ_le_of_lt hi

/-- The normalizer dominates the list size times its smallest weight. -/
theorem rectangle (hk : k < 0) (n : ℕ) : (n:ℝ) * (n:ℝ)^k ≤ powerLawMass k n := by
  rw [powerLawMass_eq_sumPow]
  have h := sum_le_sum (s := range n) fun _ hi => rank_floor hk (mem_range.mp hi)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  exact h

/-- Lower bound obtained by retaining the smallest rank weight at
every location. It also preserves a logarithmic factor at k=−1. -/
theorem slow_decay (hk : k < 0) (hn : 1 ≤ n) :
    (n:ℝ)^(k+1) * Real.sqrt n ≤ 128 * powerLawMass k n * T k n := by
  have hn' : 0 < n := hn
  let g : ℕ → ℝ := fun _ => (n:ℝ)^k * Real.sqrt n
  have hs (i : ℕ) (hi : i < n) : (g i)^2 ≤ ((i:ℝ)+1)^k * powerLawMass k n := by
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    have h := mul_le_mul (rank_floor hk hi) (rectangle hk n) (by positivity) (by positivity)
    linarith only [h]
  have ht (i : ℕ) (hi : i < n) : g i ≤ ((i:ℝ)+1)^k * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (rank_floor hk hi) (Real.sqrt_nonneg _)
  have he := prefix_payment hn (le_refl n) k g hs ht
  simp only [g,sum_const,card_range,nsmul_eq_mul] at he
  rw [Real.rpow_add (by positivity),Real.rpow_one]
  linarith only [he]

theorem light_lower (ha : -1 < k) (hb : k < 0) :
    IsBigO atTop (fun n : ℕ => Real.sqrt n) (T k) := by
  have ho := (sumPow_isTheta_pos ha).1
  rw [isBigO_iff] at ho
  obtain ⟨c,hc⟩ := ho
  refine IsBigO.of_bound (128*c) ?_
  filter_upwards [hc,eventually_ge_atTop 1] with n hs hn
  have hn' : 0 < n := hn
  have ht := nonnegative k hn
  rw [Real.norm_of_nonneg (sumPow_nonneg _ _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← powerLawMass_eq_sumPow] at hs
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg ht]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^(k+1) by positivity)
  have he := mul_le_mul_of_nonneg_right hs ht
  linarith only [he,slow_decay hb hn]

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
