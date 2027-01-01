/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Reciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding the high-density part at exponent minus one

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior.Zipf
open Strategy.Unknown
variable {n : ℕ}

theorem head_nonneg (n : ℕ) : 0 ≤ head n :=
  div_nonneg (sumPow_nonneg _ _) (Real.sqrt_nonneg _)

/-- The part above the density threshold has no iterated logarithm. -/
theorem head_upper (hn : 1 ≤ n) : head n ≤ 4 * (Real.sqrt n / harmSum n) := by
  obtain ⟨hm,_,hc,_⟩ := range_bound hn
  have hh := zero_lt_one.trans_le (harmonic hn).1
  have ht : (1:ℝ) ≤ threshold n := by exact_mod_cast hm
  have hf : (threshold n:ℝ)+1 ≤ 2 * (n / harmSum n) := by linarith
  have hs := Real.sqrt_le_sqrt hf
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_div (by positivity)] at hs
  have hb := sumPow_upper_neg (by norm_num : (-1:ℝ) < -(1/2)) (by norm_num) (threshold n)
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num,← Real.sqrt_eq_rpow,
    Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow] at hb
  have ha := hb.trans (div_le_div_of_nonneg_right hs (by positivity))
  refine (div_le_div_of_nonneg_right ha (Real.sqrt_nonneg _)).trans ?_
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt (harmSum n) * Real.sqrt (harmSum n) = harmSum n :=
    Real.mul_self_sqrt hh.le
  have h : 0 < Real.sqrt (harmSum n) := Real.sqrt_pos.mpr hh
  field_simp
  nlinarith [congrArg (· * Real.sqrt n) h2,
    congrArg (· * Real.sqrt n) h3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end Prior.Zipf

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
