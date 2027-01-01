/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Distinct.Control
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Circle chord and the frequency error in §IV.A
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Distinct

open Word Modes
open Real (pi sqrt sin cos)
variable {β γ w : ℝ}

/-- The distance between phase points is twice the sine of half the difference. -/
theorem chord (u v : ℝ) : ‖phase u-phase v‖ = 2*|sin ((u-v)/2)| := by
  have he : phase u - phase v =
      phase ((u+v)/2) * (2*Complex.I*sin ((u-v)/2)) := by
    rw [← phase_gap, mul_sub, ← phase_add, ← phase_add,
      show (u+v)/2 + (u-v)/2 = u by ring,show (u+v)/2 + -((u-v)/2) = v by ring]
  rw [he,norm_mul,phase_norm,one_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,
    mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- The principal angle is bounded by the chord times π/2. -/
theorem arc {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ pi) (hv : 0 ≤ v) (hv' : v ≤ pi) :
    |u-v| ≤ pi/2 * ‖phase u-phase v‖ := by
  have he : |(u-v)/2| ≤ pi/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := Real.mul_abs_le_abs_sin he
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at hh
  rw [chord]
  linarith

/-- The phase discrepancy can also be bounded componentwise. -/
theorem cartesian_bound (u v : ℝ) :
    ‖phase u-phase v‖ ≤ |cos u-cos v| + |sin u-sin v| := by
  have he : phase u-phase v = ((cos u-cos v:ℝ):ℂ) + ((sin u-sin v:ℝ):ℂ)*Complex.I := by
    rw [cartesian,cartesian,Complex.ofReal_sub,Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]

/-- The endpoint-free sine estimate underlying the complex error in (4.3). -/
theorem sine_bound (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 < sin (offset β γ)) :
    |sin (ω β γ w)-sin (offset β γ)| * sin (offset β γ) ≤ 4*w := by
  have hp : 0 ≤ sin (ω β γ w) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  exact (sin_distance hp hs).trans (by linarith [cos_close β γ hw hu])

/-- A quantitative phase error, uniform in the gap after multiplication
by the limiting sine. -/
theorem phase_bound (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 < sin (offset β γ)) :
    ‖phase (ω β γ w)-phase (offset β γ)‖ * sin (offset β γ) ≤ 6*w := by
  apply (mul_le_mul_of_nonneg_right (cartesian_bound _ _) hs.le).trans
  have hu' := mul_le_of_le_one_right
    (abs_nonneg (cos (ω β γ w)-cos (offset β γ))) (Real.sin_le_one (offset β γ))
  linarith only [hu',cos_close β γ hw hu,sine_bound hw hu hs]

end Qatlib.Papers.RecurGrover00.MainResults.Distinct
