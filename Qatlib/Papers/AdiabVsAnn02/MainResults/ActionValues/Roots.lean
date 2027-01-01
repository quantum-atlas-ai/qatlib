/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Factor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two positive arguments for logarithms in the action formula
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

namespace Cubic

variable {P : Cubic} {a b x : ℝ}

/-- The first logarithm uses the sum of a root and its linear part. -/
def long (P : Cubic) (a b x : ℝ) := P.radius a b x+P.axis a b x

/-- Numerator of the second logarithm argument. -/
def mixed (P : Cubic) (a b x : ℝ) :=
  P.radius a b 1*P.radius a b x+P.axis a b 1*P.axis a b x+2*P.A*P.secant a b

/-- The second logarithm takes account of the pole at weight one. -/
def short (P : Cubic) (a b x : ℝ) := P.mixed a b x/(1-x)

/-- The first logarithm argument is positive everywhere. -/
theorem long_pos (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    0 < P.long a b x := by
  have h := neg_le_abs (P.axis a b x)
  exact neg_lt_iff_pos_add.mp (h.trans_lt (radius_gt hp hk x))

/-- The numerator stays positive even when the two linear factors
have opposite signs. -/
theorem mixed_pos (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    0 < P.mixed a b x := by
  have h := neg_le_abs (P.axis a b 1*P.axis a b x)
  rw [abs_mul] at h
  have ht := h.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (radius_gt hp hk 1).le (radius_gt hp hk x) (abs_nonneg _) (radius_pos hp hk 1))
  unfold mixed
  linarith only [ht,mul_pos hp hk]

/-- The second logarithm argument is positive before the right pole. -/
theorem short_pos (hp : 0 < P.A) (hk : 0 < P.secant a b) (hx : x < 1) :
    0 < P.short a b x := div_pos (mixed_pos hp hk _) (sub_pos.mpr hx)

private theorem product {u v r t z : ℝ} (hr : r^2 = u^2+z) (ht : t^2 = v^2+z) :
    (u-v)*(u*t+r*v)+(t-r)*(r*t+u*v+z) = 0 := by
  linear_combination r*ht - t*hr

/-- Algebraic cancellation in the derivative of the second logarithm. -/
theorem mixed_eq (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    P.A*(1-x)*(P.axis a b 1*P.radius a b x+P.radius a b 1*P.axis a b x)+
      (P.radius a b x-P.radius a b 1)*P.mixed a b x = 0 := by
  rw [show P.A*(1-x) = P.axis a b 1-P.axis a b x by unfold axis; ring]
  exact product (radius_sq hp hk 1) (radius_sq hp hk x)

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
