/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Match.Ceiling

@[expose] public section

/-!
# Common real coordinates for the three alignment conditions on page six
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Attainment

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- In each of the three cases of §IV.B a common phase makes the marked
coordinate real and the leading unmarked coordinate imaginary. -/
theorem frame (w : ℝ) (x y : ℂ) (h : relative β x y = 0 ∨ x = 0 ∨ y = 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z * scale w x = ((sqrt w * ‖x‖:ℝ):ℂ) ∧
      z * lead β w y = -Complex.I * ((sqrt (1-w)*‖y‖:ℝ):ℂ) := by
  rcases h with h|rfl|rfl
  · exact ⟨_,phase_norm _,Match.real_axis w x,Match.imaginary_axis w x y h⟩
  · refine ⟨-Complex.I*phase (β/2)*phase (-y.arg),by simp [phase_norm],?_,?_⟩
    · simp [scale]
    · rw [← Match.real_axis,lead]
      calc
        _ = -Complex.I*(phase (β/2)*phase (-(β/2)))*
            (phase (-y.arg)*scale (1-w) y) := by ring
        _ = _ := by rw [opposite,mul_one]
  · exact ⟨_,phase_norm _,Match.real_axis w x,by simp [lead,scale]⟩

/-- The two real coefficients of the exact transfer in this frame. -/
def tilt (β w : ℝ) : ℝ := cos (β/2)*sqrt w / radius β w

/-- Unmarked coefficient of the exact transfer in the common frame. -/
def stretch (β w : ℝ) : ℝ := sqrt (1-w) / radius β w

/-- These coefficients form a real unit vector. -/
theorem unit (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) :
    tilt β w ^ 2 + stretch β w ^ 2 = 1 := by
  have hr := (sub_pos.mpr hu).trans_le (radius_bounds hw.le hu.le hs.le).1
  rw [tilt,stretch,div_pow,div_pow,← add_div,div_eq_iff (by positivity),mul_pow,
    Real.sq_sqrt hw.le,Real.sq_sqrt (sub_nonneg.mpr hu.le),radius_sq hw.le hu.le hs.le]
  linear_combination w * Real.sin_sq_add_cos_sq (β/2)

end Qatlib.Papers.RecurGrover00.MainResults.Attainment
