/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A scalar margin compensating for the different probabilities of the two data branches
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)

variable {u x d f t : ℝ}

/-- For `f ≥ 1/4` the magnitude of the oscillating correction to the
required success probability is bounded by this quantity. -/
def threshold (f : ℝ) := 4/5 + |sin (4*pi*f)|/(40*f)

theorem threshold_le (hf : 0 < f) : threshold f ≤ 4/5 + 1/(40*f) :=
  add_le_add le_rfl (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))

theorem remote (hf : 3/4 ≤ f) : threshold f ≤ 5/6 := by
  apply le_trans (threshold_le (by linarith))
  have hd := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ) < 30)
    (show 30 ≤ 40*f by linarith)
  linarith

/-- At a tie the sine correction vanishes, and nearby it grows only
linearly in the distance to the tie. -/
theorem central (hu : |u| ≤ 1/4) {k : ℕ} (hk : 1 ≤ k)
    (he : f = (k : ℝ)+1/2+u) : threshold f < envelope u := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hf : 5/4 ≤ f := by linarith [(abs_le.mp hu).1]
  unfold envelope
  rcases le_or_gt (9/100) |u| with hm | hm
  · have hd := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ) < 50)
      (show 50 ≤ 40*f by linarith)
    have hh := threshold_le (show 0 < f by linarith)
    have ht := pow_le_pow_left₀ (by norm_num) hm 2
    rw [sq_abs] at ht
    linarith
  have hx : 141/100 < f := by linarith [(abs_lt.mp hm).1]
  have hc : sin (4*pi*f) = sin (4*pi*u) := by
    rw [show 4*pi*f = 4*pi*u + ((2*k+1 : ℕ) : ℝ) * (2*pi) by rw [he]; push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  have hb : |sin (4*pi*f)| / (40*f) ≤ 223/1000 * |u| := by
    rw [hc]
    apply (div_le_iff₀ (by linarith)).mpr
    apply le_trans Real.abs_sin_le_abs
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4*pi)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 4*pi ≤ 223/1000 * (40*f) by linarith [Real.pi_lt_d4]) (abs_nonneg u)]
  unfold threshold
  have hs := sq_nonneg (|u|-223/2500)
  nlinarith only [hs, hb, sq_abs u]

/-- Once `f ≥ 1`, the two neighbouring bins alone suffice, including
either side of a tie. -/
theorem interior {k : ℕ} (hk : 1 ≤ k) (he : f = (k:ℝ)+d)
    (hd : 0 < d) (hd' : d < 1) : threshold f < sincSq d + sincSq (d-1) := by
  by_cases hu : |d-1/2| ≤ 1/4
  · exact (central hu hk (by linarith)).trans_le (two_bins hu)
  have hf : 3/4 ≤ f := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  apply lt_of_le_of_lt (remote hf)
  by_cases hl : d ≤ 1/4
  · exact corner hd hl
  have hh : 1-d ≤ 1/4 := by
    by_contra! h
    exact hu (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hc := corner (sub_pos.mpr hd') hh
  rwa [show 1-d-1 = -d by ring, sinc_neg, show 1-d = -(d-1) by ring, sinc_neg, add_comm] at hc

end Qatlib.Papers.QCounting98.MainResults.Conditional
