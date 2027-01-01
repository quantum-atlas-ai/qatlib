/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.Means

@[expose] public section

/-!
# Real transfer in the common-angle example
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}

/-- The exact real value left after the two phase factors cancel. -/
def amplitude (w : ℝ) : ℝ :=
  (sqrt w / 2 + sqrt (1-w) * h) / radius (pi/2) w

/-- The squared normalization factor is 1−w/2. -/
theorem radius_exact (hw : 0 ≤ w) (hu : w ≤ 1) :
    radius (pi/2) w ^ 2 = 1 - w/2 := by
  rw [radius_sq hw hu angle.le,show pi/2/2 = pi/4 by ring, Real.sin_pi_div_four]
  change 1-w*h^2 = _
  rw [half_sq]
  ring

/-- The transfer differs from the leading h term already at order √w. -/
theorem transfer_real (hw : 0 < w) (hu : w < 1) :
    transfer (pi/2) w (k (reference w) input) (l (reference w) input) = amplitude w := by
  have hr := lt_of_lt_of_le (sub_pos.mpr hu) (radius_bounds hw.le hu.le angle.le).1
  have he := transfer_eq hw hu angle (k (reference w) input) (l (reference w) input)
  rw [marked_mean hw,leading hu,show pi/2/2 = pi/4 by ring,Real.cos_pi_div_four] at he
  have ht := congrArg Complex.ofReal half_sq
  rw [Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at ht
  have hrh : radius (pi/2) w * amplitude w = sqrt w/2 + sqrt (1-w)*h :=
    mul_div_cancel₀ _ hr.ne'
  apply mul_left_cancel₀ (show (radius (pi/2) w:ℂ) ≠ 0 by exact_mod_cast hr.ne')
  rw [he,← Complex.ofReal_mul (radius (pi/2) w) (amplitude w),hrh,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div (sqrt w) 2,Complex.ofReal_ofNat]
  change (h:ℂ)*sqrt w*h + _ = _
  linear_combination (sqrt w:ℂ)*ht

/-- Squared amplitude with a transparent residual term. -/
theorem squared (hw : 0 < w) (hu : w < 1) :
    amplitude w ^ 2 = 1/2 + h * sqrt w * sqrt (1-w) / (1-w/2) := by
  have hd : 0 < 1-w/2 := by linarith
  rw [amplitude,div_pow,radius_exact hw.le hu.le]
  rw [div_eq_iff hd.ne',add_mul,div_mul_cancel₀ _ hd.ne']
  nlinarith only [Real.sq_sqrt hw.le,Real.sq_sqrt (sub_nonneg.mpr hu.le),
    congrArg (fun x : ℝ => (sqrt (1-w))^2*x) half_sq]

/-- This is a real peak at the quarter turn. -/
theorem larger (hw : 0 < w) (hu : w < 1) : h ≤ amplitude w := by
  have hh : 0 ≤ h := by unfold h; positivity
  have hr := radius_nonneg (pi/2) w
  have hg : 0 ≤ amplitude w := by unfold amplitude; positivity
  apply le_of_sq_le_sq _ hg
  rw [half_sq,squared hw hu]
  have hd : 0 < 1-w/2 := by linarith
  exact le_add_of_nonneg_right (by positivity)

end Qatlib.Papers.RecurGrover00.MainResults.Example
