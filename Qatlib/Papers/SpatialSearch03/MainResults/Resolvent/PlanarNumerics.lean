/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.HarmonicInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Numerical intervals for the logarithm and exponential at the two circle scales

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

theorem log_four : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,log_pow]
  norm_num

theorem log_pi_interval : 1.14472 < log π ∧ log π < 1.144731 := by
  have hlo := Real.log_lt_log (by norm_num) Real.pi_gt_d6
  have hhi := Real.log_lt_log Real.pi_pos Real.pi_lt_d6
  constructor
  · apply lt_trans _ hlo
    have h := abs_log_sub_add_sum_range_le
      (by norm_num : |(1:ℝ)-3.141592/4| < 1) 10
    rw [sub_sub_cancel,log_div (by norm_num) (by norm_num),log_four] at h
    norm_num [sum_range_succ] at h ⊢
    linarith [(abs_le.mp h).1,Real.log_two_gt_d9]
  · apply lt_trans hhi
    have h := abs_log_sub_add_sum_range_le
      (by norm_num : |(1:ℝ)-3.141593/4| < 1) 10
    rw [sub_sub_cancel,log_div (by norm_num) (by norm_num),log_four] at h
    norm_num [sum_range_succ] at h ⊢
    linarith [(abs_le.mp h).2,Real.log_two_lt_d9]

theorem exp_six : exp 6 = exp 1 ^ 6 := by
  rw [Real.exp_one_pow]
  norm_num

theorem exp_two_pi_interval : 510 < exp (2*π) ∧ exp (2*π) < 539 := by
  have h0 : 2*π = 6 + (2*π - 6) := by ring
  rw [h0,exp_add,exp_six]
  constructor
  · have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283)
      Real.exp_one_gt_d9.le 6
    have h2 : 1.28 ≤ exp (2*π - 6) := by linarith [Real.pi_gt_d6,add_one_le_exp (2*π-6)]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul h1 h2 (by norm_num) (by positivity))
  · have h1 := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 6
    have h2 := Real.one_sub_div_pow_le_exp_neg (n:=16) (t:=0.284) (by norm_num)
    rw [Real.exp_neg] at h2
    have h3 : exp (2*π-6) ≤ ((1-(0.284:ℝ)/16)^16)⁻¹ := by
      apply le_trans (b:=exp 0.284) (Real.exp_le_exp.mpr (by linarith [pi_lt_d6]))
      have ht := inv_anti₀ (by norm_num) h2
      simpa only [inv_inv,Nat.cast_ofNat] using ht
    exact lt_of_le_of_lt (mul_le_mul h1 h3 (exp_pos _).le (by positivity)) (by norm_num)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
