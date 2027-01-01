/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform witness for the separation of Corollary 2.6

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics

namespace Spike
variable {n : ℕ}

theorem lower (hn : 1 ≤ n) :
    Real.sqrt n / 2 ≤ classicalAverageQueries (prior n) := by
  have hn' : 0 < n := hn
  have hu : (0:ℝ) < Real.sqrt n := by positivity
  have he : (1 / Real.sqrt n) / (n:ℝ) * (n * ((n:ℝ)+1) / 2) =
      Real.sqrt n / 2 + 1 / Real.sqrt n / 2 := by
    have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    field_simp
    nlinarith
  unfold classicalAverageQueries
  rw [split_mean hn,sum_rank,he]
  simp only [Nat.cast_zero, zero_add,mul_one]
  exact (le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (sub_nonneg.mpr (unit hn)))

theorem upper (hn : 1 ≤ n) : adviceSqrtSum (prior n) ≤ 2 := by
  have hn' : 0 < n := hn
  have hu : (0:ℝ) < Real.sqrt n := by positivity
  have h : ∑ i : Fin n, Real.sqrt ((i.val : ℝ)+1) ≤ n * Real.sqrt n := by
    calc
      _ ≤ ∑ _ : Fin n, Real.sqrt n := by
        refine sum_le_sum fun i _ => Real.sqrt_le_sqrt ?_
        exact_mod_cast Nat.succ_le_of_lt i.isLt
      _ = _ := by simp
  unfold adviceSqrtSum
  rw [split_mean hn]
  simp only [Nat.cast_zero,zero_add,Real.sqrt_one,mul_one]
  have he : (1 / Real.sqrt n) / (n:ℝ) * (n * Real.sqrt n) = 1 := by
    field_simp
  have hl := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (1 / Real.sqrt n) / (n:ℝ) by positivity)
  rw [he] at hl
  linarith only [hl,show 0 ≤ 1 / Real.sqrt n by positivity]

/-- A supplementary witness for the simultaneous quantifier reading.
A single family gives bounded quantum cost and classical Ω(√n). -/
theorem simultaneous (hn : 2 ≤ n) :
    Real.sqrt n ≤ 4 * Deterministic.optimum (prior n) ∧
    Strategy.optimum (prior n) ≤ 2 * (Real.pi * Real.exp 1) := by
  have h : 1 ≤ n := by omega
  have hd := Deterministic.multiplicative hn (law h) (decreasing h)
  have hq := Strategy.multiplicative hn (law h) (decreasing h)
  refine ⟨by linarith only [lower h,hd.2.1],hq.2.2.trans ?_⟩
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (upper h) (by positivity)

theorem all_exponents :
    (∀ ε : ℝ, 0 < ε →
      IsBigO atTop (fun n : ℕ => (n:ℝ) ^ (1/2 - ε))
        (fun n => Deterministic.optimum (prior n))) ∧
    IsBigO atTop (fun n => Strategy.optimum (prior n)) (fun _ : ℕ => (1:ℝ)) := by
  constructor
  · intro ε hε
    refine IsBigO.of_bound 4 ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hh := (simultaneous hn).1
    rw [Real.sqrt_eq_rpow] at hh
    have hl : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact (Real.rpow_le_rpow_of_exponent_le hl (sub_le_self _ hε.le)).trans
      (hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
        (by norm_num) : _ ≤ 4 * |Deterministic.optimum (prior n)|))
  · refine IsBigO.of_bound (2 * (Real.pi * Real.exp 1)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : 1 ≤ n := by omega
    have hl := (Strategy.multiplicative hn (law h) (decreasing h)).1
    rw [Real.norm_of_nonneg (zero_le_one.trans hl),norm_one,mul_one]
    exact (simultaneous hn).2

end Spike

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
