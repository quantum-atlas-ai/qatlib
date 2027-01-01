/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Root
public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Gates

@[expose] public section

/-!
# Uniform remainders for the common-angle gap and eigenvalues
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Word Modes
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- The cubic remainder in (4.4), before multiplication by a unit phase. -/
theorem sine_error (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    |sin (ω β β w) - 2*sin (β/2)*sqrt w| ≤ 2*w*sqrt w := by
  have hr := radius_bounds hw hu hs
  rw [sine hw hu hs, ← mul_sub_one,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ 2*sin (β/2)*sqrt w),abs_of_nonpos (sub_nonpos.mpr hr.2)]
  have hm := mul_le_mul_of_nonneg_left (show -(radius β w-1) ≤ w by linarith [hr.1])
    (by positivity : 0 ≤ 2*sin (β/2)*sqrt w)
  refine hm.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (Real.sin_le_one (β/2))
    (show 0 ≤ w*sqrt w by positivity)]

/-- Equation (4.4) with an explicit absolute error for the complex difference. -/
theorem gap_error (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    ‖phase (minus β β w) - phase (plus β β w) -
      4*Complex.I*phase β*sin (β/2)*sqrt w‖ ≤ 4*w*sqrt w := by
  rw [gap,show (β+β)/2 = β by ring]
  have he : 2*Complex.I*phase β*sin (ω β β w) -
      4*Complex.I*phase β*sin (β/2)*sqrt w = 2*Complex.I*phase β*
      ((sin (ω β β w) - 2*sin (β/2)*sqrt w : ℝ):ℂ) := by push_cast;ring
  rw [he,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,phase_norm,
    Complex.norm_real,Real.norm_eq_abs]
  linarith only [sine_error hw hu hs]

/-- The common real correction to both normalised eigenvalues is at most twice w. -/
theorem cosine_error (β : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) :
    |cos (ω β β w) - 1| ≤ 2*w := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)),cosine_eq β hw hu]
  linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos β) hw]

end Qatlib.Papers.RecurGrover00.MainResults.Equal
