/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Single

@[expose] public section

/-!
# The unmodified final grid uses an integer multiple of the pilot precision
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Frequency

private theorem coarse {c k x : ℝ} (hc : 10 ≤ c) (hx : 147 / 100 * c ≤ x)
    (hk : 0 ≤ k) (hu : k ≤ x + 717 / 1000) :
    c * k^2 < (c + 1) * x^2 := by
  have hl : 0 < c := by linarith
  have hd : 0 < x := by linarith
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hu 2) hl.le
  have ha := mul_le_mul_of_nonneg_right hx hd.le
  have hb := mul_le_mul_of_nonneg_left (show 147 / 10 ≤ x by linarith) hl.le
  linarith only [he, ha, hb, hl]

private theorem separated {c k x : ℝ} (hc : 1 ≤ c)
    (hk : 3 * c + 2 ≤ 2 * k) (hu : k ≤ x + 717 / 1000) :
    c * k^2 < (c + 1) * x^2 := by
  have h0 : 0 ≤ k - 717 / 1000 := by linarith
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h0 (show k - 717 / 1000 ≤ x by linarith) 2)
    (show 0 ≤ c + 1 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ k - (3 * c / 2 + 1) by linarith)
    (show 0 ≤ k + (3 * c / 2 + 1) - 2 * (c + 1) * (717 / 1000) by linarith)
  have h₃ := mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ c - 1 by linarith)
  linarith only [h₁, h₂, h₃, hc]

private theorem small {c k x : ℝ} (hc : 1 ≤ c) (hl : c ≤ 7)
    (hx : 147 / 100 * c ≤ x) (hk : 0 ≤ k) (h : 2 * k ≤ 3 * c + 1) :
    c * k^2 < (c + 1) * x^2 := by
  have hp : 0 < c := by linarith
  have hz := pow_le_pow_left₀ hk (show k ≤ (3 * c + 1) / 2 by linarith) 2
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hx 2) (show 0 ≤ c + 1 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ c - 1 by linarith) (show 0 ≤ 7 - c by linarith)
  have h₃ : k ^ 2 < (c + 1) * ((147 / 100) ^ 2 * c) := by
    linarith only [hz, h₂, hc, hl]
  linarith only [mul_lt_mul_of_pos_left h₃ hp, h₁]

/-- Discreteness matters at small multiplicative factors. The `0.717` displacement
always obeys the required upper error at a legal integer output bin. -/
theorem upper_square {c k : ℕ} (hc : 1 ≤ c) {x : ℝ} (hx : 147 / 100 * c ≤ x)
    (hu : (k : ℝ) ≤ x + 717 / 1000) :
    (c : ℝ) * k ^ 2 < ((c : ℝ) + 1) * x ^ 2 := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  by_cases hg : 10 ≤ c
  · exact coarse (by exact_mod_cast hg) hx (Nat.cast_nonneg _) hu
  by_cases hk : 3 * c + 2 ≤ 2 * k
  · exact separated hc' (by exact_mod_cast hk) hu
  by_cases hl : c ≤ 7
  · exact small hc' (by exact_mod_cast hl) hx (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : 2 * k ≤ 3 * c + 1))
  rcases (by omega : c = 8 ∨ c = 9) with rfl | rfl
  · have h : (k : ℝ) ≤ 12 := by exact_mod_cast (by omega : k ≤ 12)
    norm_num at hx ⊢
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k) h 2]
  rcases (by omega : k ≤ 13 ∨ k = 14) with h | rfl
  · have h' : (k : ℝ) ≤ 13 := by exact_mod_cast h
    norm_num at hx ⊢
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k) h' 2]
  norm_num at hx hu ⊢
  nlinarith

/-- The lower side of the squared-frequency window needs no integrality assumption. -/
theorem lower_square {c k x : ℝ} (hc : 1 ≤ c)
    (hx : 147 / 100 * c ≤ x) (hk : x - 717 / 1000 ≤ k) :
    (c - 1) * x ^ 2 < c * k ^ 2 := by
  have hp : 0 < x := by linarith
  have h := pow_le_pow_left₀ (show 0 ≤ x - 717 / 1000 by linarith) hk 2
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ c by linarith),
    mul_le_mul_of_nonneg_right hx hp.le, hc, mul_pos (show 0 < c by linarith) hp]

end Qatlib.Papers.QCounting98.MainResults.Frequency
