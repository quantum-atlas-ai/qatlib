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
# Cancelling the two turning points in the derivative of the phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

namespace Cubic

variable {P : Cubic} {a b x : ℝ}

/-- Polynomial numerator of the differentiated phase. -/
def numerator (P : Cubic) (x : ℝ) := 2*P.slope x*arc x-P.value x*(1-2*x)

/-- Linear coefficient of the quadratic quotient. -/
def middle (P : Cubic) (a b : ℝ) := 5*P.A-2*P.B-4*P.A*(a+b)

/-- Constant coefficient of the quadratic quotient. -/
def last (P : Cubic) (a b : ℝ) :=
  3*P.B+(a+b)*P.middle a b+4*P.A*(a*b)

/-- Quadratic quotient of the differentiated numerator. -/
def quotient (P : Cubic) (a b x : ℝ) :=
  -4*P.A*x^2+P.middle a b*x+P.last a b

private theorem division (P : Cubic) (a b x : ℝ) :
    P.numerator x - pair a b x*P.quotient a b x =
      (P.C+2*P.D+(a+b)*P.last a b-a*b*P.middle a b)*x+(-P.D-a*b*P.last a b) := by
  unfold numerator arc slope value pair quotient last middle
  ring

private theorem root (hx : P.Contact x) (hz : pair a b x = 0) :
    (P.C+2*P.D+(a+b)*P.last a b-a*b*P.middle a b)*x+(-P.D-a*b*P.last a b) = 0 := by
  rw [← division,numerator,hz,zero_mul,sub_zero,← hx.1,← hx.2]
  ring

/-- The numerator vanishes at both contacts, so division is exact. -/
theorem numerator_eq (hab : a < b) (ha : P.Contact a) (hb : P.Contact b) (x : ℝ) :
    P.numerator x = pair a b x*P.quotient a b x := by
  have he := linear_zero hab (root (a := a) (b := b) ha (by simp [pair]))
    (root (a := a) (b := b) hb (by simp [pair]))
  rw [← sub_eq_zero,division,he.1,he.2,zero_mul,add_zero]

/-- The value at 1 selects the positive square root. -/
theorem right_root (hab : a < b) (ha : P.Contact a) (hb : P.Contact b) (hb1 : b < 1)
    (ht : 0 ≤ P.value 1) :
    P.quotient a b 1 = P.radius a b 1 := by
  have hm : 0 < pair a b 1 := mul_pos (sub_pos.mpr (hab.trans hb1)) (sub_pos.mpr hb1)
  have he := numerator_eq hab ha hb 1
  have hf := factor hab ha hb 1
  norm_num [arc,numerator] at he hf
  rw [he,mul_pow] at hf
  have hx := mul_left_cancel₀ (pow_ne_zero 2 hm.ne') hf
  have hh : 0 ≤ P.quotient a b 1 :=
    nonneg_of_mul_nonneg_right (he ▸ ht) hm
  rw [radius,← hx,Real.sqrt_sq hh]

/-- The polynomial part and the value at 1 determine the quotient. -/
theorem partial_fraction (P : Cubic) (a b x : ℝ) :
    P.quotient a b x = (1-x)*(4*P.axis a b x-P.A-2*P.B)+P.quotient a b 1 := by
  unfold quotient middle axis bend
  ring

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
