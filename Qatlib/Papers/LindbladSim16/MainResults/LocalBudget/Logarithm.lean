/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Family

@[expose] public section

/-!
# A logarithmic comparison that allows cancellation of local terms
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalBudget

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (scale accuracy length time_ge time_pos precision_pos length_gt denominator)

variable {x y a b c t ε : ℝ}

private theorem smaller (ha : 0 < a) (hb : 0 < b) (hp : 1/4 ≤ Real.log a) (hab : a ≤ b) :
    a^2*Real.log b ≤ 5*b^2*Real.log a := by
  have hl : Real.log b ≤ Real.log a + b/a := by
    have ht := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at ht
    linarith
  have hh : a^2*(b/a) = a*b := by
    rw [sq,mul_assoc,mul_div_cancel₀ _ ha.ne']
  have hu := mul_le_mul_of_nonneg_left hl (sq_nonneg a)
  rw [mul_add,hh] at hu
  have hz : a*b ≤ b^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hab hb.le
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab 2)
    (show 0 ≤ Real.log a by linarith)
  linarith only [hu,hz,hm,mul_le_mul_of_nonneg_left hp (sq_nonneg b)]

/-- Uniform comparison on the regularized domain, including the
short initial interval where the logarithmic quotient can decrease. -/
theorem quotient (ha : 0 < a) (hb : 0 < b)
    (hp : 1/4 ≤ Real.log a) (hq : 1/4 ≤ Real.log b)
    (hc : 1 ≤ c) (hu : a ≤ c*b) :
    a^2 / Real.log a ≤ 5*c^2*(b^2 / Real.log b) := by
  have h₁ : 0 < Real.log a := by linarith
  have h₂ : 0 < Real.log b := by linarith
  have h₃ : 1 ≤ c^2 := one_le_pow₀ hc
  rw [←mul_div_assoc,div_le_div_iff₀ h₁ h₂]
  rcases le_total a b with hab|hab
  · refine (smaller ha hb hp hab).trans ?_
    gcongr
    linarith
  · have ht := pow_le_pow_left₀ ha.le hu 2
    rw [mul_pow] at ht
    refine mul_le_mul (ht.trans ?_) (Real.log_le_log hb hab) h₂.le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Normalized time x can be smaller than the original local
budget y when Hamiltonian contributions cancel. -/
theorem compare (hy : 0 ≤ y) (hc : 0 ≤ c) (hxy : x ≤ c*y) (he : 0 < ε) :
    factor (scale x) (accuracy ε) ≤ 5*(c+1)^3*factor (scale y) (accuracy ε) := by
  have ht : scale x ≤ (c+1)*scale y := by
    apply max_le
    · exact (time_ge _).trans (le_mul_of_one_le_left (time_pos _).le (by linarith))
    · exact hxy.trans (mul_le_mul (by linarith) (le_max_right _ _) hy (by positivity))
  have hx := zero_lt_one.trans (length_gt x he)
  have hz := zero_lt_one.trans (length_gt y he)
  have hl : length x ε ≤ (c+1)*length y ε := by
    have hv := Real.log_le_log (div_pos (time_pos _) (precision_pos he))
      (div_le_div_of_nonneg_right ht (precision_pos he).le)
    rw [mul_div_assoc,Real.log_mul (by positivity) (div_pos (time_pos _) (precision_pos he)).ne'] at hv
    have hs := mul_le_mul_of_nonneg_left (length_gt y he).le hc
    unfold length at *
    linarith only [hv,hs,Real.log_le_sub_one_of_pos (show 0 < c+1 by positivity)]
  have hm := quotient hx hz (denominator x he) (denominator y he) (by linarith) hl
  change scale x*length x ε^2 / Real.log (length x ε) ≤
    5*(c+1)^3*(scale y*length y ε^2 / Real.log (length y ε))
  rw [mul_div_assoc]
  have hs : 0 < Real.log (length x ε) := Real.log_pos (length_gt x he)
  refine (mul_le_mul ht hm (by positivity) (mul_nonneg (by positivity) (time_pos _).le)).trans_eq ?_
  ring

end Qatlib.Papers.LindbladSim16.MainResults.LocalBudget
