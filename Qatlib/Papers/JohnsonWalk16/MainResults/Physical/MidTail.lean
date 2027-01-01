/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rational sign test at energy -1/2

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- Remainder polynomial at energy -1/2. -/
def middleTail (z : ℝ) : ℝ :=
  (453789*z^14 + 201684*z^12 + (-152635)*z^10 +
      (-57918)*z^8 + 2198*z^6 + 2408*z^4 +
      165*z^2 + (-14))/144

/-- A polynomial identity, before imposing any restriction on z. -/
theorem middle_expansion (z : ℝ) :
    scaled z (-1/2) = -1/144 + z^2*middleTail z := by
  unfold scaled prefactor continuant middleTail
  ring

private theorem add_bound {a b c d : ℝ} (h : |a| ≤ c) (g : |b| ≤ d) :
    |a+b| ≤ c+d := (abs_add_le _ _).trans (add_le_add h g)

/-- Absolute bound obtained on the whole interval using rational endpoints. -/
theorem middle_bound (hz : |z| ≤ 1/20) :
    |middleTail z| ≤ 1/5 := by
  rw [middleTail,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 144)]
  refine le_trans (b := (453789*(1/20)^14 + 201684*(1/20)^12 + 152635*(1/20)^10 +
      57918*(1/20)^8 + 2198*(1/20)^6 + 2408*(1/20)^4 +
      165*(1/20)^2 + 14)/144) ?_ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  repeat' apply add_bound
  all_goals simp only [abs_mul,abs_neg,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ) < 453789),
    abs_of_pos (by norm_num : (0:ℝ) < 201684),
    abs_of_pos (by norm_num : (0:ℝ) < 152635),
    abs_of_pos (by norm_num : (0:ℝ) < 57918),
    abs_of_pos (by norm_num : (0:ℝ) < 2198),
    abs_of_pos (by norm_num : (0:ℝ) < 2408),
    abs_of_pos (by norm_num : (0:ℝ) < 165),
    abs_of_pos (by norm_num : (0:ℝ) < 14)]
  all_goals gcongr

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
