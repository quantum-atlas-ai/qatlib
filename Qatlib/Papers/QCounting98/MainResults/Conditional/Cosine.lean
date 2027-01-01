/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Scalars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trigonometric bounds for an offset at most a quarter from the midpoint
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)

variable {u x d f t : ℝ}

theorem pi_sq : pi^2 ≤ 987/100 := by
  nlinarith [Real.pi_pos, Real.pi_lt_d4]

theorem quarter_sq (hu : |u| ≤ 1/4) : u^2 ≤ 1/16 := by
  nlinarith [pow_le_pow_left₀ (abs_nonneg u) hu 2, sq_abs u]

theorem coarse_cos :
    1-5*u^2 ≤ lowerCos u := by
  unfold lowerCos
  nlinarith [sq_nonneg u, sq_nonneg (u^2)]

theorem lower_nonneg (hu : |u| ≤ 1/4) : 0 ≤ lowerCos u :=
  le_trans (by linarith [quarter_sq hu]) coarse_cos

/-- Halving the argument improves the quadratic lower bound enough to
control all offsets on one interval. -/
theorem cosine_lower (hu : |u| ≤ 1/4) : lowerCos u ≤ cos (pi*u) := by
  have h₁ := Real.one_sub_sq_div_two_le_cos (x := pi*u/2)
  have h₂ : 0 ≤ 1 - (pi*u/2)^2 / 2 := by
    have hb := mul_le_mul pi_sq (quarter_sq hu) (sq_nonneg _) (by norm_num)
    linarith only [hb]
  have h₃ := pow_le_pow_left₀ h₂ h₁ 2
  have h₄ : 96 ≤ pi^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 4
    linarith
  have h₅ := mul_le_mul_of_nonneg_right pi_sq (sq_nonneg u)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ u^4 by positivity)
  have he : cos (pi*u) = 2 * cos (pi*u/2)^2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  unfold lowerCos
  linarith only [he, h₃, h₅, h₆]

theorem sine_lower (hu : |d-1/2| ≤ 1/4) : lowerCos (d-1/2) ≤ sin (pi*d) := by
  have hh := cosine_lower hu
  rwa [show pi*(d-1/2) = pi*d-pi/2 by ring, Real.cos_sub_pi_div_two] at hh

end Qatlib.Papers.QCounting98.MainResults.Conditional
