/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Stability

@[expose] public section

/-!
# A common transfer estimate for both published leading terms
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Repair

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- Expand around a unit factor without dividing by a possibly small radius. -/
theorem perturb (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) {d : ℝ}
    (hd : 1-w ≤ d) (hdu : d ≤ 1) (u x y : ℂ)
    (he : (radius β w:ℂ)*u = cos (β/2) * (sqrt w:ℂ) * x + d*y) :
    ‖u-y‖ ≤ w*‖u‖ + sqrt w*‖x‖ + w*‖y‖ := by
  obtain ⟨hr,hr'⟩ := radius_bounds hw hu hs
  have ha : u-y = (((1-radius β w:ℝ):ℂ)*u + (cos (β/2):ℂ)*sqrt w*x) -
      ((1-d:ℝ):ℂ)*y := by
    rw [Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination he
  rw [ha]
  apply le_trans (norm_sub_le _ _)
  apply add_le_add
  · apply le_trans (norm_add_le _ _)
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hr'),Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hdu)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The transfer differs from the weighted leading coordinate by at most
two linear terms and a term proportional to the marked mean. -/
theorem weighted (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2))
    (x y : ℂ) (hv : ‖transfer β w x y‖ ≤ 1) (hl : ‖scale (1-w) y‖ ≤ 1) :
    ‖transfer β w x y - lead β w y‖ ≤ 2*w + sqrt w*‖scale w x‖ := by
  have hb : sqrt (1-w) ≤ 1 := by simpa using Real.sqrt_le_sqrt (show 1-w ≤ 1 by linarith)
  have hd : 1-w ≤ sqrt (1-w) := by
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hu.le),Real.sqrt_nonneg (1-w)]
  have h := perturb hw.le hu.le hs.le hd hb _ _ _ (transfer_eq hw hu hs x y)
  have he : ‖lead β w y‖ ≤ 1 := by rw [lead,norm_mul,phase_norm,one_mul]; exact hl
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hv hw.le,
    mul_le_mul_of_nonneg_left he hw.le])

end Qatlib.Papers.RecurGrover00.MainResults.Repair
