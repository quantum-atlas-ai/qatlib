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
# A certified polynomial near the two low energies

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- Cleared remainder at the two low levels. The term of degree one vanishes
after the second-order energy shift. -/
def lowTail (z s : ℝ) : ℝ :=
  (148857*z^8 + (-666768)*z^7*s + 296544*z^6*s^2 +
      967556*z^6 + (-45312)*z^5*s^3 + (-747792)*z^5*s +
      2304*z^4*s^4 + 157120*z^4*s^2 + (-346776)*z^4 +
      (-9984)*z^3*s^3 + (-127632)*z^3*s + 38400*z^2*s^2 +
      (-241656)*z^2 + (-2304)*z*s^3 + (-12864)*z*s +
      4224*s^2 + (-59168))/2304

/-- A polynomial identity, before imposing any restriction on z. -/
theorem low_expansion (z s : ℝ) :
    scaled z (level z s) =
      z^6*(2/9*(s^2-6)+z^2*lowTail z s) := by
  unfold scaled level axis prefactor continuant lowTail
  ring

private theorem add_bound {a b c d : ℝ} (h : |a| ≤ c) (g : |b| ≤ d) :
    |a+b| ≤ c+d := (abs_add_le _ _).trans (add_le_add h g)

/-- Absolute bound obtained on the whole interval using rational endpoints. -/
theorem low_bound (hz : |z| ≤ 1/20) (hs : |s| ≤ 3) :
    |lowTail z s| ≤ 60 := by
  rw [lowTail,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2304)]
  refine le_trans (b := (148857*(1/20)^8 + 666768*(1/20)^7*3 + 296544*(1/20)^6*3^2 +
      967556*(1/20)^6 + 45312*(1/20)^5*3^3 + 747792*(1/20)^5*3 +
      2304*(1/20)^4*3^4 + 157120*(1/20)^4*3^2 + 346776*(1/20)^4 +
      9984*(1/20)^3*3^3 + 127632*(1/20)^3*3 + 38400*(1/20)^2*3^2 +
      241656*(1/20)^2 + 2304*(1/20)*3^3 + 12864*(1/20)*3 +
      4224*3^2 + 59168)/2304) ?_ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  repeat' apply add_bound
  all_goals simp only [abs_mul,abs_neg,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ) < 148857),
    abs_of_pos (by norm_num : (0:ℝ) < 666768),
    abs_of_pos (by norm_num : (0:ℝ) < 296544),
    abs_of_pos (by norm_num : (0:ℝ) < 967556),
    abs_of_pos (by norm_num : (0:ℝ) < 45312),
    abs_of_pos (by norm_num : (0:ℝ) < 747792),
    abs_of_pos (by norm_num : (0:ℝ) < 2304),
    abs_of_pos (by norm_num : (0:ℝ) < 157120),
    abs_of_pos (by norm_num : (0:ℝ) < 346776),
    abs_of_pos (by norm_num : (0:ℝ) < 9984),
    abs_of_pos (by norm_num : (0:ℝ) < 127632),
    abs_of_pos (by norm_num : (0:ℝ) < 38400),
    abs_of_pos (by norm_num : (0:ℝ) < 241656),
    abs_of_pos (by norm_num : (0:ℝ) < 12864),
    abs_of_pos (by norm_num : (0:ℝ) < 4224),
    abs_of_pos (by norm_num : (0:ℝ) < 59168)]
  all_goals gcongr

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
