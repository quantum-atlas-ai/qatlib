/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# The corrected phase choice and its exceptional case
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Correction

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- The quantity multiplying cos(β/2) in the corrected balance. -/
def difference (x y : ℂ) : ℝ := ‖y‖^2-dot x y

/-- Candidate rotation computed using the two weighted means. The formula
selects π when the denominator is zero. -/
def choice (x y : ℂ) : ℝ := 2*(pi/2-Real.arctan (wedge x y / difference x y))

/-- The candidate is always an interior representative. -/
theorem range (x y : ℂ) : 0 < choice x y ∧ choice x y < 2*pi := by
  unfold choice
  have h := Real.arctan_mem_Ioo (wedge x y / difference x y)
  constructor <;> linarith [h.1,h.2]

/-- For nonzero cosine coefficient, the corrected choice is the unique
solution in the open angle interval. -/
theorem unique (x y : ℂ) (hd : difference x y ≠ 0) (hb : 0 < β) (hu : β < 2*pi) :
    error β x y = 0 ↔ β = choice x y := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos hb) (by linarith)
  have hg : error β x y = 0 ↔
      Real.tan (pi/2 - β/2) = wedge x y / difference x y := by
    rw [Real.tan_eq_sin_div_cos,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub,
      div_eq_div_iff hs.ne' hd,error,sub_eq_zero,difference,mul_comm (wedge x y)]
  rw [hg]
  constructor
  · intro h
    rw [choice,← h,Real.arctan_tan (by linarith) (by linarith)]
    ring
  · rintro rfl
    rw [choice,show pi/2 - 2*(pi/2-Real.arctan (wedge x y / difference x y))/2 =
      Real.arctan (wedge x y / difference x y) by ring,Real.tan_arctan]

/-- When the cosine coefficient vanishes, every interior rotation works
if the sine coefficient vanishes, and none works otherwise. -/
theorem exceptional (x y : ℂ) (hd : difference x y = 0) (hs : 0 < sin (β/2)) :
    error β x y = 0 ↔ wedge x y = 0 := by
  unfold difference at hd
  simp [error,hd,hs.ne']

end Qatlib.Papers.RecurGrover00.MainResults.Correction
