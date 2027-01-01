/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Exact common-angle frequency and the order of the error in (4.19)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Word Modes
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- At equal angles, the cosine identity simplifies exactly. -/
theorem cosine_eq (β : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) :
    cos (ω β β w) = 1 - w * (1 - cos β) := by
  rw [characteristic β β hw hu,cosine,show (β+β)/2 = β by ring,sub_self,zero_div,
    Real.cos_zero]
  ring

/-- The principal half-frequency lies in the first quadrant. -/
theorem quadrant (β w : ℝ) :
    0 ≤ ω β β w / 2 ∧ ω β β w / 2 ≤ pi/2 :=
  ⟨div_nonneg (Real.arccos_nonneg _) (by norm_num),div_le_div_of_nonneg_right (Real.arccos_le_pi _)
    (by norm_num)⟩

/-- Exact half-angle identity, with the nonnegative half-sine convention. -/
theorem half (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    sin (ω β β w / 2) = sin (β/2) * sqrt w := by
  obtain ⟨hl,hr⟩ := quadrant β w
  apply sin_half_eq_sqrt β _ _ _ hw hs hl (by linarith [Real.pi_pos])
  have hh := cosine_eq β hw hu
  rw [one_sub_cos_two_sin_sq] at hh
  linarith only [hh,one_sub_cos_two_sin_sq (ω β β w)]

/-- The angular frequency, as an exact arcsine at all allowed weights. -/
theorem arcsine (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    ω β β w = 2 * Real.arcsin (sin (β/2)*sqrt w) :=
  omega_eq_two_arcsin β _ w (quadrant β w).1 (quadrant β w).2 (half hw hu hs)

/-- Uniform bounds for the common-angle frequency. -/
theorem frequency (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    2*sin (β/2)*sqrt w ≤ ω β β w ∧ ω β β w ≤ pi * sin (β/2)*sqrt w := by
  obtain ⟨hl,hr⟩ := quadrant β w
  have ha := Real.sin_le hl
  have hb := Real.mul_le_sin hl hr
  rw [half hw hu hs] at ha hb
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at hb
  constructor <;> linarith

/-- The remainder in (4.19) is at most π³ times the cubed square root
divided by 24. This bound is uniform in the nonnegative half-sine. -/
theorem cubic (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 ≤ sin (β/2)) :
    |ω β β w - 2*sin (β/2)*sqrt w| ≤ pi^3 / 24 * (sqrt w)^3 := by
  obtain ⟨hl,hr⟩ := frequency hw hu hs
  have h := Real.sin_ge_sub_cube (quadrant β w).1
  rw [half hw hu hs] at h
  have he : ω β β w ≤ pi * sqrt w := hr.trans (by
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sin_le_one (β/2)) Real.pi_pos.le)
      (Real.sqrt_nonneg w))
  have hc := pow_le_pow_left₀ (show 0 ≤ ω β β w from Real.arccos_nonneg _) he 3
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [h,hc]

end Qatlib.Papers.RecurGrover00.MainResults.Equal
