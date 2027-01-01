/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar kernel near a grid point and near the zero-frequency endpoint
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)

variable {u x d f t : ℝ}

private theorem lower (h₀ : 0 < d) (h₁ : d ≤ 1/4) :
    1-10/3*d^2 ≤ sincSq d := by
  have hh := Qatlib.Papers.QCounting98.MainResults.Frequency.sine_cubic
    (show 0 ≤ pi*d by positivity)
  have hm : (1-5/3*d^2)*(pi*d) ≤ sin (pi*d) := by
    have hr := mul_le_mul_of_nonneg_right
      (show pi^2 ≤ 10 by linarith [pi_sq]) (show 0 ≤ pi*d^3 by positivity)
    linarith only [hh, hr]
  have hl : 0 ≤ 1-5/3*d^2 := by nlinarith
  have hb := pow_le_pow_left₀ (mul_nonneg hl (by positivity)) hm 2
  rw [mul_pow, mul_pow pi] at hb
  exact le_trans (show 1-10/3*d^2 ≤ (1-5/3*d^2)^2 by nlinarith [sq_nonneg (d^2)])
    ((le_div_iff₀ (by positivity)).mpr hb)

private theorem left (h₀ : 0 < d) :
    sincSq (d-1) = sincSq d * d^2 / (1-d)^2 := by
  rw [sincSq, sincSq, mul_sub, mul_one, Real.sin_sub_pi, neg_sq, show (d-1)^2 = (1-d)^2 by ring]
  by_cases h : 1-d = 0
  · simp [h]
  field_simp

private theorem right (h₀ : 0 < d) :
    sincSq (d+1) = sincSq d * d^2 / (1+d)^2 := by
  rw [sincSq, sincSq, mul_add, mul_one, Real.sin_add_pi, neg_sq, add_comm d 1]
  field_simp

/-- Nonintegral peaks with one label within a quarter bin have a margin
large enough away from frequency zero. -/
theorem corner (h₀ : 0 < d) (h₁ : d ≤ 1/4) :
    5/6 < sincSq d + sincSq (d-1) := by
  have he := lower h₀ h₁
  have hh : 19/24 ≤ sincSq d := by nlinarith
  have hp : 0 < 1-d := by linarith
  rw [left h₀]
  rcases le_or_gt d (1/5) with hl | hl
  · exact lt_of_lt_of_le (by nlinarith : 5/6 < sincSq d)
      (le_add_of_nonneg_right (by have : 0 < sincSq d := (by linarith); positivity))
  have hq : 19/384 ≤ sincSq d * d^2 / (1-d)^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg d)]
  linarith

/-- The error of the three selected bins is quadratic even for arbitrarily
small positive frequencies. -/
theorem small (h₀ : 0 < d) (h₁ : d ≤ 1/4) :
    1-2*d^2 < sincSq d + sincSq (d-1) + sincSq (d+1) := by
  have he := lower h₀ h₁
  have hp : 0 < 1-d := by linarith
  have hb : 3/4 ≤ sincSq d := by nlinarith
  have hs : 2 ≤ 1/(1-d)^2 + 1/(1+d)^2 := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 1-d^2 by nlinarith)]
  have hv := mul_le_mul (show 3/4*d^2 ≤ sincSq d*d^2 from
    mul_le_mul_of_nonneg_right hb (sq_nonneg d)) hs (by norm_num)
    (by have : 0 < sincSq d := (by linarith); positivity)
  rw [left h₀, right h₀]
  simp only [mul_add, ← mul_div_assoc, mul_one] at hv
  nlinarith only [hv, he, sq_pos_of_pos h₀]

theorem sinc_neg (d : ℝ) : sincSq (-d) = sincSq d := by
  simp [sincSq]

end Qatlib.Papers.QCounting98.MainResults.Conditional
