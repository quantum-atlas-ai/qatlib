/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Single

@[expose] public section

/-!
# The source frequency and its comparison with the unknown count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Frequency

open Real (pi sqrt)

variable {N t : ℕ}

/-- The phase parameter in Eq. (10) divided by the grid size. -/
def phase (N t : ℕ) : ℝ := Real.arcsin (sqrt ((t : ℝ) / N)) / pi

/-- When at most half the database is marked, the frequency lies in the first
quarter of the clock. This includes an empty marked set. -/
theorem phase_range (hN : 0 < N) (ht : 2 * t ≤ N) :
    0 ≤ phase N t ∧ phase N t ≤ 1 / 4 ∧
      Real.sin (pi * phase N t) = sqrt ((t : ℝ) / N) := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : (t : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith [show 2 * (t : ℝ) ≤ N by exact_mod_cast ht]
  have hh : sqrt ((t : ℝ) / N) ≤ Real.sin (pi / 4) := by
    rw [Real.sin_pi_div_four]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith⟩
  have hx := hh.trans (Real.sin_le_one _)
  unfold phase
  refine ⟨div_nonneg (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le, ?_, ?_⟩
  · have ha := (Real.arcsin_le_iff_le_sin
      ⟨by linarith [Real.sqrt_nonneg ((t : ℝ) / N)], hx⟩
      (show pi / 4 ∈ Set.Icc (-(pi / 2)) (pi / 2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).mpr hh
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin
    (by linarith [Real.sqrt_nonneg ((t : ℝ) / N)]) hx]

/-- The true marked fraction is exactly the squared sine of the phase angle. -/
theorem phase_probability (hN : 0 < N) (ht : 2 * t ≤ N) :
    Real.sin (pi * phase N t) ^ 2 = (t : ℝ) / N := by
  rw [(phase_range hN ht).2.2, Real.sq_sqrt (by positivity)]

/-- The pilot phase is positive precisely on the positive-count range used by CountRel. -/
theorem phase_pos (hp : 0 < t) (ht : 2 * t ≤ N) : 0 < phase N t := by
  have hn : 0 < N := by omega
  exact div_pos (Real.arcsin_pos.mpr (Real.sqrt_pos_of_pos (by positivity))) Real.pi_pos

/-- A constant-factor comparison controls both the lower and the upper query scale.
Neither the phase nor this comparison is an input to the program. -/
theorem phase_scale (hp : 0 < t) (ht : 2 * t ≤ N) :
    1 / 4 ≤ phase N t * sqrt ((N : ℝ) / t) ∧ phase N t * sqrt ((N : ℝ) / t) ≤ 1 / 2 := by
  have hn : 0 < N := by omega
  have h := phase_range hn ht
  have hu : pi * phase N t ≤ pi / 2 := by
    linarith [mul_le_mul_of_nonneg_left h.2.1 Real.pi_pos.le, Real.pi_pos]
  have hh := mul_nonneg Real.pi_pos.le h.1
  have h₁ : sqrt ((t : ℝ) / N) ≤ 4 * phase N t := by
    rw [← h.2.2]
    exact (Real.sin_le hh).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_lt_d2]) h.1)
  have h₂ : 2 * phase N t ≤ sqrt ((t : ℝ) / N) := by
    rw [← h.2.2]
    simpa only [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] using Real.mul_le_sin hh hu
  have he : sqrt ((t : ℝ) / N) * sqrt ((N : ℝ) / t) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (t : ℝ) / N * (N / (t : ℝ)) = 1 by field_simp,
      Real.sqrt_one]
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg ((N : ℝ) / t))]
  linarith only [he, mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg ((N : ℝ) / t))]

end Qatlib.Papers.QCounting98.MainResults.Frequency
