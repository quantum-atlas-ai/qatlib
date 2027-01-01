/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Derivatives
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Numerator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Elementary expression evaluated at the two contact points
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

namespace Cubic

variable {P : Cubic} {a b x : ℝ}

/-- The non-phase part of a primitive in the open interval. -/
def endpoint (P : Cubic) (a b x : ℝ) :=
  (2/P.A)*P.radius a b x+((-P.A-2*P.B)/(2*P.A))*log (P.long a b x)
    +(1/2)*log (P.short a b x)

/-- Derivative of the elementary expression, including at both
turning points because the right pole is outside their interval. -/
theorem endpoint_deriv (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (hb1 : b < 1) (hp : 0 < P.A) (hk : 0 < P.secant a b) (ht : 0 ≤ P.value 1)
    (hx : x < 1) :
    HasDerivAt (P.endpoint a b)
      (P.quotient a b x/(2*(1-x)*P.radius a b x)) x := by
  have h₀ := (radius_deriv hp hk x).const_mul (2/P.A)
  have h₁ := (long_deriv hp hk x).const_mul ((-P.A-2*P.B)/(2*P.A))
  have h₂ := (short_deriv hp hk hx).const_mul (1/2)
  convert (h₀.add h₁).add h₂ using 1
  · rfl
  rw [partial_fraction,right_root hab ha hb hb1 ht]
  have hr := (radius_pos hp hk x).ne'
  have hx1 := (sub_pos.mpr hx).ne'
  field_simp
  ring

/-- Subtracting the endpoints gives a ratio form for both logarithms. -/
theorem difference (hab : a < b) (hb1 : b < 1) (hp : 0 < P.A) (hk : 0 < P.secant a b) :
    P.endpoint a b b-P.endpoint a b a =
      (2/P.A)*(P.radius a b b-P.radius a b a)+
      ((-P.A-2*P.B)/(2*P.A))*log (P.long a b b/P.long a b a)+
      (1/2)*log (P.short a b b/P.short a b a) := by
  rw [log_div (long_pos hp hk b).ne' (long_pos hp hk a).ne',
    log_div (short_pos hp hk hb1).ne' (short_pos hp hk (hab.trans hb1)).ne']
  unfold endpoint
  ring

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
