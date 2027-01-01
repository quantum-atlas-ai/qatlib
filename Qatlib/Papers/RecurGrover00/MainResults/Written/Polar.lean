/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Written.Formula

@[expose] public section

/-!
# The norm term of Eq. (4.17) in the original phase convention
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Written

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- The doubled relative angle in the last line of (4.17). -/
def relative (β : ℝ) (x y : ℂ) : ℝ := 2*((pi-β)/2 + y.arg - x.arg)

/-- Squaring the polar form puts the argument at twice its original value. -/
theorem square (x : ℂ) : x^2 = (‖x‖:ℂ)^2 * phase (2*x.arg) := by
  have he : (‖x‖:ℂ)*phase x.arg = x := by
    rw [phase,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]
  rw [two_mul,phase_add,← sq,← mul_pow,he]

private theorem shift (β : ℝ) (x y : ℂ) :
    phase (2*x.arg) * phase (relative β x y) =
      -(phase (-(β/2))^2 * phase (2*y.arg)) := by
  rw [← phase_add, sq, ← phase_add, ← phase_add, ← half_turn]
  congr 1
  unfold relative
  ring

/-- Remove the common phase from the squared norm difference. -/
theorem angle_term (hw : 0 ≤ w) (hu : w ≤ 1) (β : ℝ) (x y : ℂ) :
    ‖scale w x ^ 2 - lead β w y ^ 2‖ =
      ‖((1-w:ℝ):ℂ) * (‖y‖:ℂ)^2 * phase (relative β x y) + w * (‖x‖:ℂ)^2‖ := by
  have he : (sqrt w : ℂ)^2 = w := by exact_mod_cast Real.sq_sqrt hw
  have hg : (sqrt (1-w):ℂ)^2 = ((1-w:ℝ):ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hu)
  have ha : scale w x ^ 2 - lead β w y ^ 2 = phase (2*x.arg) *
      (((1-w:ℝ):ℂ) * (‖y‖:ℂ)^2 * phase (relative β x y) + w * (‖x‖:ℂ)^2) := by
    rw [scale,lead,scale,mul_pow,mul_pow,mul_pow,he,hg,square x,square y]
    linear_combination -(((1-w:ℝ):ℂ) * (‖y‖:ℂ)^2) * shift β x y
  rw [ha,norm_mul,phase_norm,one_mul]

end Qatlib.Papers.RecurGrover00.MainResults.Written
