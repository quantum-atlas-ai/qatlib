/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Rounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The per-label search scale in the introductory comparison

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Schedule
variable {n j : ℕ} {p : ℝ}

/-- The effective search length at a target, including mass zero. -/
def scale (n : ℕ) (p : ℝ) :=
  if 1/(n:ℝ) < p then 1 / Real.sqrt p else Real.sqrt n

/-- The cutoff scale stays between one and the uniform search scale,
and its squared value times the marked probability is at most one. -/
theorem scales (hn : 0 < n) (hp : 0 ≤ p) (hu : p ≤ 1) :
    1 ≤ scale n p ∧ scale n p ≤ Real.sqrt n ∧ p * scale n p ^2 ≤ 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by positivity
  unfold scale
  split
  · next h =>
    have hq : 0 < p := (show 0 < 1/(n:ℝ) by positivity).trans h
    have hr := Real.sqrt_pos.mpr hq
    have hw := (div_lt_iff₀ h0).mp h
    refine ⟨(le_div_iff₀ hr).mpr (by simpa using Real.sqrt_le_one.mpr hu),?_,?_⟩
    · rw [div_le_iff₀ hr,← Real.sqrt_mul (by positivity),Real.one_le_sqrt,mul_comm]
      exact hw.le
    · rw [div_pow,Real.sq_sqrt hp,one_pow,mul_one_div,div_self hq.ne']
  · next h =>
    refine ⟨Real.one_le_sqrt.mpr hn',le_rfl,?_⟩
    rw [Real.sq_sqrt h0.le]
    exact (le_div_iff₀ h0).mp (le_of_not_gt h)

/-- Advice mass weighted by this scale gives the two sums of Section 1.1. -/
theorem weighted_scale (hn : 0 < n) (p : ℝ) :
    p * scale n p =
    (if 1/(n:ℝ) < p then Real.sqrt p else 0) +
    Real.sqrt n * (if p ≤ 1/(n:ℝ) then p else 0) := by
  by_cases h : 1/(n:ℝ) < p
  · have hq := (show 0 < 1/(n:ℝ) by positivity).trans h
    rw [scale,ite_eq_left h,ite_eq_right (not_le.mpr h),mul_zero,add_zero,
      mul_one_div,div_sqrt_self p hq,ite_eq_left h]
  · rw [scale,ite_eq_right h,ite_eq_right h,ite_eq_left (le_of_not_gt h),zero_add,mul_comm]

end Schedule

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
