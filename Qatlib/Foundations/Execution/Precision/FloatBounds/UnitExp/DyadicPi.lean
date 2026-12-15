/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A dyadic approximation to π

The significand of the stored literal `0x1.921fb54442d18p+1` is interpreted as an
exact rational. The directional error follows from a decimal enclosure for π.
-/

@[expose] public section

namespace Qatlib.Foundations.FloatBounds.UnitExp

/-- The exact rational value of the binary64 literal `0x1.921fb54442d18p+1`. -/
def dyadicPi : ℚ := 884279719003555 / 2 ^ 48

/-- The stored literal is below π, with a deficit of less than `2 · 10⁻¹⁶`. -/
theorem dyadic_pi_deficit : 0 < Real.pi - (dyadicPi : ℝ) ∧
    Real.pi - (dyadicPi : ℝ) < 2 / 10 ^ 16 := by
  have h : (dyadicPi : ℝ) = 884279719003555 / 281474976710656 := by
    norm_num [dyadicPi]
  rw [h]
  constructor
  · linarith [Real.pi_gt_d20]
  · linarith [Real.pi_lt_d20]

/-- The binary64 π literal differs from π by less than `2 · 10⁻¹⁶` in absolute value. -/
theorem abs_dyadic_pi_sub_pi_lt : |(dyadicPi : ℝ) - Real.pi| < 2 / 10 ^ 16 := by
  rw [abs_sub_comm, abs_of_pos dyadic_pi_deficit.1]
  exact dyadic_pi_deficit.2

end Qatlib.Foundations.FloatBounds.UnitExp
