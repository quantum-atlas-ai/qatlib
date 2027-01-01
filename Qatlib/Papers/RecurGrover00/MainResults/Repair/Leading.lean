/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Distance

@[expose] public section

/-!
# Comparison with the unweighted leading approximation in (4.16)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Repair

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- A small marked weight keeps the unweighted unmarked mean bounded. -/
theorem unmarked_bound (hu : w ≤ 1/2) (y : ℂ) (hl : ‖scale (1-w) y‖ ≤ 1) :
    ‖y‖ ≤ 2 := by
  have hh : 1/2 ≤ sqrt (1-w) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  rw [scale_norm] at hl
  linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg y)]

/-- The correction to the leading term in (4.16) is controlled at
small weights before taking any absolute squares. -/
theorem unweighted (hw : 0 < w) (hu : w ≤ 1/2) (hs : 0 < sin (β/2))
    (x y : ℂ) (hv : ‖transfer β w x y‖ ≤ 1) (hl : ‖scale (1-w) y‖ ≤ 1) :
    ‖transfer β w x y - phase (-(β/2))*y‖ ≤ 3*w + sqrt w*‖scale w x‖ := by
  have hu' : w < 1 := by linarith
  have h := transfer_eq hw hu' hs x y
  have he : (radius β w:ℂ) * transfer β w x y =
      cos (β/2) * (sqrt w:ℂ) * scale w x + ((1-w:ℝ):ℂ)*(phase (-(β/2))*y) := by
    rw [h]
    unfold lead scale
    have hs' : (sqrt (1-w) : ℂ)^2 = ((1-w:ℝ):ℂ) := by
      exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hu'.le)
    linear_combination (phase (-(β/2))*y)*hs'
  have h₀ := perturb hw.le hu'.le hs.le le_rfl (by linarith : 1-w ≤ 1) _ _ _ he
  have hy : ‖phase (-(β/2))*y‖ ≤ 2 := by
    rw [norm_mul,phase_norm,one_mul]
    exact unmarked_bound hu y hl
  exact h₀.trans (by linarith only [mul_le_mul_of_nonneg_left hv hw.le,
    mul_le_mul_of_nonneg_left hy hw.le])

end Qatlib.Papers.RecurGrover00.MainResults.Repair
