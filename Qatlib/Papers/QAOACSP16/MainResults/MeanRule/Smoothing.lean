/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Ramp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error from smoothing the sign choice

Only the central band can change the sign score. An independent
bound for the centered sum itself loses at most T in those units.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open PredicateFour.CSPFamily

/-- Absolute value of the printed sign, including either tie convention. -/
theorem abs_sign (b : Bool) (x : ℝ) : |sign b x| = 1 := by
  unfold sign
  cases Centered.choose b x <;> norm_num

/-- The indicator of the smoothing interval is nonnegative. -/
theorem band_nonneg (T x : ℝ) : 0 ≤ band T x := by unfold band;split <;> norm_num

/-- A squared band indicator equals itself. -/
theorem band_sq (T x : ℝ) : band T x ^ 2 = band T x := by unfold band;split <;> norm_num

variable {T : ℝ} (hT : 0 ≤ T)
include hT

/-- Closed form including zero, which is indifferent to the tie bit. -/
theorem ramp_eq (b : Bool) (x : ℝ) :
    ramp T x = (T^2 - (max (T-|x|) 0)^2) * sign b x := by
  unfold ramp
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · have hs : sign b x = -1 := by simp [sign,Centered.choose,hx,not_lt.mpr hx.le]
    rw [hs,abs_of_neg hx,max_eq_right hx.le,max_eq_right (show x-T ≤ 0 by linarith),
      sub_neg_eq_add,add_comm T x]
    ring
  · rw [abs_zero,sub_zero,zero_add,max_eq_left hT,max_eq_right (show 0-T ≤ 0 by linarith)]
    simp
  have hs : sign b x = 1 := by simp [sign,Centered.choose,hx]
  rw [hs,abs_of_pos hx,max_eq_left hx.le,max_eq_left (show 0 ≤ x+T by linarith)]
  rcases le_total x T with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Pointwise gain on the centered sum after smoothing. -/
theorem self (x : ℝ) : T^2*(|x|-T) ≤ x*ramp T x := by
  rw [ramp_eq hT true,mul_left_comm,mul_comm x (sign true x),
    show sign true x*x = |x| from Centered.maximize _ _]
  rcases le_total |x| T with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)).trans
      (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _)
        (max_le (sub_le_self _ (abs_nonneg _)) hT) _)) (abs_nonneg _))
  rw [max_eq_right (sub_nonpos.mpr h)]
  linarith only [pow_nonneg hT 3]

/-- The printed sign loses at most the absolute score on the central band. -/
theorem restore (b : Bool) (x y : ℝ) :
    y*ramp T x ≤ T^2*(y*sign b x + |y| * band T x) := by
  rw [ramp_eq hT b]
  by_cases h : |x| ≤ T
  · have hp : 0 ≤ max (T-|x|) 0 := le_max_right _ _
    have hu : max (T-|x|) 0 ≤ T := max_le (sub_le_self _ (abs_nonneg _)) hT
    have hs : -(y*sign b x) ≤ |y| := by
      exact (neg_le_abs _).trans_eq (by rw [abs_mul,abs_sign,mul_one])
    have h₁ := mul_le_mul_of_nonneg_left hs (sq_nonneg (max (T-|x|) 0))
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 2) (abs_nonneg y)
    rw [band,ite_eq_left h]
    linarith only [h₁,h₂]
  rw [band,ite_eq_right h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  exact le_of_eq (by ring)

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
