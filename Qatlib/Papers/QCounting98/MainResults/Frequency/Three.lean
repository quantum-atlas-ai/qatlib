/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Windows

@[expose] public section

/-!
# A three-bin lower bound to control premature stopping
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Frequency

open Real (pi sqrt)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath

variable {P : ℕ}

open Finset
open scoped Classical

private def three (u d : ℝ) : ℝ :=
  u ^ 2 / (d ^ 2) + u ^ 2 / ((d + 1) ^ 2) + u ^ 2 / ((d + 2) ^ 2)

private theorem three_lower (d a b : ℝ) (ha : 2 / 5 ≤ a) (h₁ : a ≤ d) (h₂ : d ≤ b)
    (hb : b ≤ 47 / 100) :
    three ((1 - (22 / 7 * (1 / 2 - a)) ^ 2 / 2) / (22 / 7)) b ≤
      three (Real.sin (pi * d) / pi) d := by
  have hp : pi ≤ 22 / 7 := by linarith [Real.pi_lt_d4]
  have h0 : 0 ≤ pi / 2 - pi * d := by nlinarith [Real.pi_pos]
  have h3 : pi / 2 - pi * d ≤ 22 / 7 * (1 / 2 - a) := by
    nlinarith [mul_le_mul hp (show 1 / 2 - d ≤ 1 / 2 - a by linarith)
      (show 0 ≤ 1 / 2 - d by linarith) (by norm_num : (0 : ℝ) ≤ 22 / 7)]
  have h4 : 0 ≤ 1 - (22 / 7 * (1 / 2 - a)) ^ 2 / 2 := by
    nlinarith [pow_le_pow_left₀ (h0.trans h3)
      (show 22 / 7 * (1 / 2 - a) ≤ 1 by linarith) 2]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := pi / 2 - pi * d)
  rw [Real.cos_pi_div_two_sub] at hcos
  have hs : 1 - (22 / 7 * (1 / 2 - a)) ^ 2 / 2 ≤ Real.sin (pi * d) := by
    linarith [pow_le_pow_left₀ h0 h3 2]
  have hh := (div_le_div_of_nonneg_left h4 Real.pi_pos hp).trans
    (div_le_div_of_nonneg_right hs Real.pi_pos.le)
  have hd : 0 < d := by linarith
  have hq := div_nonneg h4 (by norm_num : (0 : ℝ) ≤ 22 / 7)
  unfold three
  gcongr

/-- Three consecutive offsets cover slightly more than half the mass throughout the
critical interval. The proof uses two rational subintervals and a quadratic cosine bound. -/
theorem three_scalar {d : ℝ} (hl : 2 / 5 ≤ d) (hu : d ≤ 47 / 100) :
    101 / 200 ≤ Real.sin (pi * d) ^ 2 / (pi ^ 2 * d ^ 2) +
      Real.sin (pi * d) ^ 2 / (pi ^ 2 * (d + 1) ^ 2) +
      Real.sin (pi * d) ^ 2 / (pi ^ 2 * (d + 2) ^ 2) := by
  have he : three (Real.sin (pi * d) / pi) d =
      Real.sin (pi * d) ^ 2 / (pi ^ 2 * d ^ 2) +
      Real.sin (pi * d) ^ 2 / (pi ^ 2 * (d + 1) ^ 2) +
      Real.sin (pi * d) ^ 2 / (pi ^ 2 * (d + 2) ^ 2) := by
    simp only [three, div_pow, div_div]
  rw [← he]
  rcases le_total d (9 / 20) with h | h
  · exact le_trans (by norm_num [three])
      (three_lower d (2 / 5) (9 / 20) le_rfl hl h (by norm_num))
  exact le_trans (by norm_num [three])
    (three_lower d (9 / 20) (47 / 100) (by norm_num) h hu le_rfl)

end Qatlib.Papers.QCounting98.MainResults.Frequency
