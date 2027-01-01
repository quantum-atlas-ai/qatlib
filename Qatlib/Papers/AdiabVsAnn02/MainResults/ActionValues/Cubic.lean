/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cubic tangent to the semicircle at two distinct points
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

/-- Coefficients in descending order of a cubic in the weight fraction. -/
structure Cubic where
  /-- Cubic coefficient. -/
  A : ℝ
  /-- Quadratic coefficient. -/
  B : ℝ
  /-- Linear coefficient. -/
  C : ℝ
  /-- Constant coefficient. -/
  D : ℝ

/-- Square of the vertical coordinate of the semicircle. -/
def arc (x : ℝ) := x*(1-x)

/-- Product of the two linear factors at the contact points. -/
def pair (a b x : ℝ) := (x-a)*(x-b)

namespace Cubic

variable (P : Cubic) {a b x : ℝ}

/-- The polynomial. -/
def value (x : ℝ) := P.A*x^3+P.B*x^2+P.C*x+P.D

/-- Its ordinary derivative. -/
def slope (x : ℝ) := 3*P.A*x^2+2*P.B*x+P.C

/-- The square agrees with the semicircle equation through first order. -/
def Contact (x : ℝ) := P.value x ^ 2 = arc x ∧
  2*P.value x*P.slope x = 1-2*x

/-- Constant term of the quotient by the quadratic through the two points. -/
def bend (a b : ℝ) := P.B+P.A*(a+b)

/-- The linear quotient. -/
def axis (a b x : ℝ) := P.A*x+P.bend a b

/-- Slope of the line through the two contact points. -/
def secant (a b : ℝ) := P.C+P.bend a b*(a+b)-P.A*(a*b)

/-- Intercept of the same line. -/
def offset (a b : ℝ) := P.D-P.bend a b*(a*b)

/-- The linear remainder. -/
def chord (a b x : ℝ) := P.secant a b*x+P.offset a b

/-- Division by the two linear factors leaves the secant line. -/
theorem divide (a b x : ℝ) : P.value x = pair a b x*P.axis a b x+P.chord a b x := by
  unfold value pair axis chord offset secant bend
  ring

/-- Differentiated division identity. -/
theorem divide_slope (a b x : ℝ) : P.slope x =
    (2*x-(a+b))*P.axis a b x+pair a b x*P.A+P.secant a b := by
  unfold slope pair axis secant bend
  ring

/-- The values determine the slope when the two arguments are distinct. -/
theorem increment (a b : ℝ) :
    P.value b-P.value a = (b-a)*P.secant a b := by
  rw [P.divide a b b,P.divide a b a]
  unfold pair chord
  ring

/-- Two distinct zeroes suffice to identify a linear function. -/
theorem linear_zero {l m : ℝ} (hab : a < b) (ha : l*a+m = 0) (hb : l*b+m = 0) :
    l = 0 ∧ m = 0 := by
  have he : (b-a)*l = 0 := by linarith only [ha,hb]
  have hl := (mul_eq_zero.mp he).resolve_left (sub_pos.mpr hab).ne'
  exact ⟨hl,by simpa only [hl,zero_mul,zero_add] using ha⟩

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
