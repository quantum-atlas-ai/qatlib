/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Balance

@[expose] public section

/-!
# The exact mean-energy test expressed in the two input coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Correction

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}
open Attainment

/-- The normalized form of the exact two-mode transfer. -/
theorem combine (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (x y : ℂ) :
    transfer β w x y =
      (tilt β w:ℂ) * scale w x + (stretch β w:ℂ)*lead β w y := by
  have hr := (sub_pos.mpr hu).trans_le (radius_bounds hw.le hu.le hs.le).1
  have hr' : (radius β w:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply mul_left_cancel₀ hr'
  rw [transfer_eq hw hu hs x y,tilt,stretch,Complex.ofReal_div,Complex.ofReal_div,
    Complex.ofReal_mul,mul_add,← mul_assoc _ (_ / _),← mul_assoc _ (_ / _),
    mul_div_cancel₀ _ hr',mul_div_cancel₀ _ hr']

/-- Exact equality reduces to the real projection of the rotated initial means. -/
theorem criterion (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (x y : ℂ) :
    score (scale w x) (transfer β w x y) = energy w x y ↔
      tilt β w * ‖lead β w y‖^2 = stretch β w * dot (scale w x) (lead β w y) := by
  have he : energy w x y = ‖scale w x‖^2+‖lead β w y‖^2 := by
    rw [energy,scale_norm,lead_norm,mul_pow,mul_pow,Real.sq_sqrt hw.le,
      Real.sq_sqrt (sub_nonneg.mpr hu.le)]
  rw [he,combine hw hu hs,balanced _ _ (Attainment.unit hw hu hs)]

/-- Formula for the projection in the original complex means. -/
theorem projection (β w : ℝ) (x y : ℂ) :
    dot (scale w x) (lead β w y) =
      sqrt w * sqrt (1-w) * (cos (β/2) * dot x y + sin (β/2) * wedge x y) := by
  rw [lead,cartesian,Real.cos_neg,Real.sin_neg]
  simp only [dot,wedge,scale,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

end Qatlib.Papers.RecurGrover00.MainResults.Correction
