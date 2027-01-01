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
# Rational sign test at energy -5/6

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- Remainder polynomial at energy -5/6. -/
def leftTail (z : ℝ) : ℝ :=
  (4084101*z^14 + 1815156*z^12 + (-558747)*z^10 +
      (-296058)*z^8 + (-43470)*z^6 + 1312*z^4 +
      569*z^2 + 46)/1296

/-- A polynomial identity, before imposing any restriction on z. -/
theorem left_expansion (z : ℝ) :
    scaled z (-5/6) = 1/432 + z^2*leftTail z := by
  unfold scaled prefactor continuant leftTail
  ring

private theorem add_bound {a b c d : ℝ} (h : |a| ≤ c) (g : |b| ≤ d) :
    |a+b| ≤ c+d := (abs_add_le _ _).trans (add_le_add h g)

/-- Absolute bound obtained on the whole interval using rational endpoints. -/
theorem left_bound (hz : |z| ≤ 1/20) :
    |leftTail z| ≤ 1/10 := by
  rw [leftTail,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1296)]
  refine le_trans (b := (4084101*(1/20)^14 + 1815156*(1/20)^12 + 558747*(1/20)^10 +
      296058*(1/20)^8 + 43470*(1/20)^6 + 1312*(1/20)^4 +
      569*(1/20)^2 + 46)/1296) ?_ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  repeat' apply add_bound
  all_goals simp only [abs_mul,abs_neg,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ) < 4084101),
    abs_of_pos (by norm_num : (0:ℝ) < 1815156),
    abs_of_pos (by norm_num : (0:ℝ) < 558747),
    abs_of_pos (by norm_num : (0:ℝ) < 296058),
    abs_of_pos (by norm_num : (0:ℝ) < 43470),
    abs_of_pos (by norm_num : (0:ℝ) < 1312),
    abs_of_pos (by norm_num : (0:ℝ) < 569),
    abs_of_pos (by norm_num : (0:ℝ) < 46)]
  all_goals gcongr

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
