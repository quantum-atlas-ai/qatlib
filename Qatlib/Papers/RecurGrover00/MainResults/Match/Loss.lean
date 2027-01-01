/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Match.Projection
public import Qatlib.Papers.RecurGrover00.MainResults.Match.Leading

@[expose] public section

/-!
# The residual after angle adjustment is at most linear even for large marked means
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Match

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

/-- The imaginary coordinate after the common gauge rotation obeys
a closed equation, since the marked perturbation is then real. -/
theorem transverse (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2))
    (x y : ℂ) (h : relative β x y = 0) :
    radius β w * (phase (-x.arg)*transfer β w x y).im = -((1-w)*‖y‖) := by
  have hh := transfer_eq hw hu hs x y
  have he : (radius β w:ℂ)*(phase (-x.arg)*transfer β w x y) =
      (cos (β/2):ℂ)*sqrt w*(phase (-x.arg)*scale w x) +
        sqrt (1-w)*(phase (-x.arg)*lead β w y) := by
    linear_combination phase (-x.arg)*hh
  rw [real_axis,imaginary_axis w x y h] at he
  have ht := congrArg Complex.im he
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    add_zero,zero_add,neg_zero,sub_zero] at ht
  rw [Complex.mul_im]
  linear_combination ht - ‖y‖ * Real.sq_sqrt (sub_nonneg.mpr hu.le)

/-- The adjusted exact envelope recovers all of the marked mean energy
and at least the fraction 1−w of the unmarked mean energy. -/
theorem aligned_lower (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2))
    (x y : ℂ) (h : relative β x y = 0) :
    w*‖x‖^2 + (1-w)^2*‖y‖^2 ≤ score (scale w x) (transfer β w x y) := by
  let z := phase (-x.arg)*transfer β w x y
  have hr : (1-w)^2*‖y‖^2 ≤ z.im^2 := by
    rw [← mul_pow,← neg_sq,← transverse hw hu hs x y h,mul_pow]
    have ha := radius_nonneg β w
    have hb := (radius_bounds hw.le hu.le hs.le).2
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by simpa using pow_le_pow_left₀ ha hb 2)
  rw [← rotate _ _ _ (phase_norm (-x.arg)), real_axis]
  refine le_trans ?_ (projected _ _)
  rw [mul_pow,Real.sq_sqrt hw.le]
  exact add_le_add le_rfl hr

end Qatlib.Papers.RecurGrover00.MainResults.Match
