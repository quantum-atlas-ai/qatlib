/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Angle

@[expose] public section

/-!
# Control of the exact square-root factor in the common-angle gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Word Modes
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- The positive factor that multiplies the half-sine in the gap. -/
def radius (β w : ℝ) : ℝ := cos (ω β β w / 2)

/-- The branch of the half-angle is fixed by arccos. -/
theorem radius_nonneg (β w : ℝ) : 0 ≤ radius β w :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [(quadrant β w).1,Real.pi_pos]) (quadrant β w).2

/-- The exact factor in (4.4) and (4.14), before taking the asymptotic limit. -/
theorem radius_sq (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    radius β w ^ 2 = 1 - w * sin (β/2)^2 := by
  have h := Real.sin_sq_add_cos_sq (ω β β w / 2)
  rw [half hw hu hs,mul_pow,Real.sq_sqrt hw] at h
  unfold radius
  linarith

/-- The cosine factor is at least one minus the marked weight. -/
theorem radius_bounds (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    1-w ≤ radius β w ∧ radius β w ≤ 1 := by
  have hh : radius β w ≤ 1 := Real.cos_le_one _
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs (Real.sin_le_one _) 2) hw
  have he := mul_le_of_le_one_right (radius_nonneg β w) hh
  exact ⟨by nlinarith only [ht,he,radius_sq hw hu hs],hh⟩

/-- A strictly positive half-sine excludes the degenerate reference rotation. -/
theorem nontrivial (hs : 0 < sin (β/2)) : phase β ≠ 1 := by
  intro he
  have hh := congrArg Complex.re he
  rw [cartesian] at hh
  have h : cos β = 1 := by
    simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,Complex.one_re,mul_zero,zero_mul,sub_zero,add_zero] using hh
  nlinarith [one_sub_cos_two_sin_sq β]

/-- The exact factorization of the sine retains the small root. -/
theorem sine (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    sin (ω β β w) = 2 * sin (β/2) * sqrt w * radius β w := by
  have h := Real.sin_two_mul (ω β β w / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),half hw hu hs] at h
  unfold radius
  linarith

end Qatlib.Papers.RecurGrover00.MainResults.Equal
