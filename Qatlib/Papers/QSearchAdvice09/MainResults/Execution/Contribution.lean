/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Comparison
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A prefix lower bound for all power-law costs

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

/-- Both pieces of the introductory comparison dominate u when its
square is below the mass and u is below the uniform-search charge. -/
theorem contribution (hn : 0 < n) {p u : ℝ} (hs : u^2 ≤ p)
    (ht : u ≤ p * Real.sqrt n) : u ≤ p * Schedule.scale n p := by
  rw [Schedule.weighted_scale hn]
  by_cases h : 1/(n:ℝ) < p
  · rw [ite_eq_left h,ite_eq_right (not_le.mpr h),mul_zero,add_zero]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hs))
  rw [ite_eq_right h,ite_eq_left (le_of_not_gt h),zero_add,mul_comm]
  exact ht

/-- Bound the contribution of a prefix before division by the
normalizing power sum. This also permits an incomplete last block. -/
theorem prefix_payment (hn : 1 ≤ n) (hm : m ≤ n) (k : ℝ) (g : ℕ → ℝ)
    (hs : ∀ i < m, (g i)^2 ≤ ((i:ℝ)+1)^k * powerLawMass k n)
    (ht : ∀ i < m, g i ≤ ((i:ℝ)+1)^k * Real.sqrt n) :
    ∑ i ∈ range m, g i ≤ 128 * powerLawMass k n * T k n := by
  let p := powerLawProb k n
  let c := powerLawMass k n
  have hc : 0 < c := powerLawMass_pos k n hn
  have hp := law hn k
  let f := fun x : Fin n => p x * Schedule.scale n (p x)
  have hx (x : Fin n) (hi : x ∈ front n m) : g x.val ≤ c * f x := by
    have h := (mem_front x).mp hi
    rw [mul_comm c,← div_le_iff₀ hc]
    dsimp only [f]
    apply contribution hn
    · rw [div_pow]
      change _ ≤ ((x.val:ℝ)+1)^k / c
      have he : (g x.val)^2 / c^2 = (g x.val)^2 / c / c := by ring
      rw [he]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hc).mpr (hs _ h)) hc.le
    · change _ ≤ ((x.val:ℝ)+1)^k / c * Real.sqrt n
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (ht _ h) hc.le
  have hh : (∑ x ∈ front n m, g x.val) = ∑ i ∈ range m, g i := by
    rw [front_sum _ hm]
    refine sum_congr rfl fun i hi => ?_
    rw [beyond,dite_eq_left ((mem_range.mp hi).trans_le hm)]
  have hsum : ∑ x, f x ≤ 128 * T k n := by
    have h := (two_sided hn hp).2.1
    rw [comparison_eq hn] at h
    exact h
  rw [← hh]
  refine (sum_le_sum hx).trans ?_
  rw [← mul_sum,mul_comm (128:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) hsum
  intro x _ _
  exact mul_nonneg (hp.1 x) (zero_le_one.trans (Schedule.scales hn (hp.1 x) (point hp x)).1)

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
