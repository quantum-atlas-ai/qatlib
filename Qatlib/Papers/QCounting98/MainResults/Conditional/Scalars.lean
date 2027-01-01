/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Frequency.Single
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two polynomial inequalities for the conditional Fourier error on page 9
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)

variable {u x d f t : ℝ}

/-- A lower envelope for the two adjacent bins when the fractional offset
from the midpoint is `u`. -/
def envelope (u : ℝ) := 1013/1250 + 5/4 * u^2

/-- A quartic lower approximation to the cosine, with argument divided by π. -/
def lowerCos (u : ℝ) := 1 - 987/200 * u^2 + 3*u^4

/-- Positivity after clearing the pair of sinc denominators. The variable
`t` is the squared distance from the midpoint. -/
theorem polynomial (ht : 0 ≤ t) (hu : t ≤ 1/16) :
    987/100 * (1-4*t)^2 * (1013/1250+5/4*t) ≤
      8*(1-987/200*t+3*t^2)^2*(1+4*t) := by
  apply sub_nonneg.mp
  have hh : 0 ≤ 1/16-t := sub_nonneg.mpr hu
  calc
    _ = 22151168/15625*(1/16-t)^5 +
        4915040256/15625*t*(1/16-t)^4 +
        12892436992/15625*t^2*(1/16-t)^3 +
        2311360384/3125*t^3*(1/16-t)^2 +
        3766818048/15625*t^4*(1/16-t) +
        214064032/15625*t^5 := by ring
    _ ≥ 0 := by positivity

/-- Near the zero label, the third allowed bin supplies extra mass. -/
theorem edge_polynomial (hl : -(1/4) ≤ u) (hh : u ≤ 1/4) :
    0 < (13/1250+5/4*u^2)*(u+1/2)*(u+3/2)^2 +
      1/10*(1-5*u^2)^2*(u+1/2)-1/40*(u+3/2)^2 := by
  rcases lt_or_ge u 0 with hs | hs
  · have ha : 0 ≤ u+1/4 := by linarith
    have hb : 0 < -u := by linarith
    calc
      _ = 751/100*(-u)^5 +
          10681/250*(u+1/4)*(-u)^4 +
          46579/625*(u+1/4)^2*(-u)^3 +
          30626/625*(u+1/4)^3*(-u)^2 +
          288/25*(u+1/4)^4*(-u) +
          3488/625*(u+1/4)^5 := by ring
      _ > 0 := by positivity
  rcases hs.eq_or_lt with he | he
  · subst u
    norm_num
  have ha : 0 ≤ 1/4-u := sub_nonneg.mpr hh
  calc
    _ = 3488/625*(1/4-u)^5 +
        5536/125*u*(1/4-u)^4 +
        112546/625*u^2*(1/4-u)^3 +
        243417/625*u^3*(1/4-u)^2 +
        513077/1250*u^4*(1/4-u) +
        415277/2500*u^5 := by ring
    _ > 0 := by positivity

end Qatlib.Papers.QCounting98.MainResults.Conditional
