/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Angle

@[expose] public section

/-!
# The off-diagonal phase and the signs of the common-angle modes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Word Modes
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- Resolve the factor containing the reference rotation into a half-phase. -/
theorem factor (β : ℝ) :
    phase β - 1 = 2 * Complex.I * phase (β/2) * Real.sin (β/2) := by
  have h := congrArg (fun z => phase (β/2) * z) (phase_gap (β/2))
  rw [mul_sub,opposite,← phase_add,show β/2 + β/2 = β by ring] at h
  rw [h]
  ring

/-- The marked diagonal is a cosine and a purely imaginary correction. -/
theorem marked (β : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) :
    aa β β w = -phase β * ((cos (ω β β w):ℂ) +
      2*Complex.I * sin (β/2) * cos (β/2) * w) := by
  have h : sin β = 2*sin (β/2)*cos (β/2) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.sin_two_mul (β/2)
  have h₁ : phase β = (cos β : ℂ)+ (2*sin (β/2)*cos (β/2) : ℝ)*Complex.I := by
    rw [cartesian,h]
  rw [aa,cosine_eq β hw hu,h₁]
  push_cast
  ring

/-- The factor relevant to the sign of (4.15) is exp(−iβ/2). -/
theorem off_diagonal (β w : ℝ) :
    bb β w = -phase β * (2*Complex.I * sin (β/2) * phase (-(β/2)) * (1-w)) := by
  have he : phase β * phase (-(β/2)) = phase (β/2) := by
    rw [← phase_add,show β + -(β/2) = β/2 by ring]
  rw [bb,← neg_sub, factor]
  linear_combination (2*Complex.I * sin (β/2) * (1-w)) * he

/-- Positive branch of Eq. (4.14) with the full sine and cosine factors. -/
theorem plus_exact (β w : ℝ) :
    phase (plus β β w) =
      -phase β * ((cos (ω β β w):ℂ) + Complex.I*sin (ω β β w)) := by
  rw [plus,half_turn,phase_add,show (β+β)/2 = β by ring,cartesian (ω β β w)]
  ring

/-- Negative branch of the same exact equation. -/
theorem minus_exact (β w : ℝ) :
    phase (minus β β w) =
      -phase β * ((cos (ω β β w):ℂ) - Complex.I*sin (ω β β w)) := by
  rw [minus,half_turn,sub_eq_add_neg,phase_add,show (β+β)/2 = β by ring,
    cartesian (-ω β β w),Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

end Qatlib.Papers.RecurGrover00.MainResults.Equal
