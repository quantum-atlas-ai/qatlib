/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Integer

@[expose] public section

/-!
# Transport of exact squared-frequency inequalities through the sine readout
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Frequency

open Real (pi)

private theorem sin_chord {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ pi) :
    x * Real.sin y ≤ y * Real.sin x := by
  have h : ConvexOn ℝ (Set.Icc 0 pi) (fun t => -Real.sin t) :=
    neg_convexOn_iff.mpr strictConcaveOn_sin_Icc.concaveOn
  have hr := h.secant_mono (a := 0) (x := x) (y := y)
    (by simp [Real.pi_pos.le]) ⟨hx.le, hxy.trans hy⟩
    ⟨hx.le.trans hxy, hy⟩ hx.ne' (hx.trans_le hxy).ne' hxy
  have hs : Real.sin y / y ≤ Real.sin x / x := by
    simpa only [Real.sin_zero, neg_zero, sub_zero, neg_div, neg_le_neg_iff] using hr
  linarith only [(div_le_div_iff₀ (hx.trans_le hxy) hx).mp hs]

/-- A one-sided squared angle ratio survives the sine readout in the increasing quadrant. -/
theorem scaled_sine {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxu : x ≤ pi / 2) (hyu : y ≤ pi / 2) (ha : 0 ≤ a) (hab : a < b)
    (h : a * x ^ 2 < b * y ^ 2) : a * Real.sin x ^ 2 < b * Real.sin y ^ 2 := by
  have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy (by linarith [Real.pi_pos])
  rcases le_total x y with hxy | hxy
  · have hp : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [Real.pi_pos])
    have hsxy := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(pi/2) ≤ x)
      hyu hxy
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hsxy 2) ha).trans_lt
      (mul_lt_mul_of_pos_right hab (sq_pos_of_pos hs))
  have hr := sin_chord hy hxy (by linarith [Real.pi_pos])
  have hp : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [Real.pi_pos])
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hy.le hp) hr 2) ha
  have h₂ := mul_lt_mul_of_pos_right h (sq_pos_of_pos hs)
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos hy)).mp
  linarith only [h₁, h₂]

/-- The label displacement on the final grid controls the strict relative error in
the amplitude estimate. The multiplier is an arbitrary positive integer. -/
theorem relative_readout {c k : ℕ} (hc : 1 ≤ c) {x s : ℝ}
    (hx : 147 / 100 * c ≤ x) (hs : 0 < s) (hd : |x - k| ≤ 717 / 1000)
    (h₁ : s * x ≤ pi / 2) (h₂ : s * k ≤ pi / 2) :
    |Real.sin (s * k) ^ 2 - Real.sin (s * x) ^ 2| < Real.sin (s * x) ^ 2 / c := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hp : 0 < (c : ℝ) := by linarith
  have h : 0 < x := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  have hk : 0 < (k : ℝ) := by linarith
  have ha := mul_lt_mul_of_pos_left
    (upper_square hc hx (k := k) (by linarith)) (sq_pos_of_pos hs)
  have hb := mul_lt_mul_of_pos_left
    (lower_square hc' hx (k := k) (by linarith)) (sq_pos_of_pos hs)
  have hu' := scaled_sine (mul_pos hs hk) (mul_pos hs h) h₂ h₁ hp.le
    (show (c : ℝ) < (c : ℝ) + 1 by linarith) (by linarith only [ha])
  have hl' := scaled_sine (mul_pos hs h) (mul_pos hs hk) h₁ h₂
    (show 0 ≤ (c : ℝ) - 1 by linarith) (show (c : ℝ) - 1 < c by linarith)
    (by linarith only [hb])
  rw [lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Qatlib.Papers.QCounting98.MainResults.Frequency
