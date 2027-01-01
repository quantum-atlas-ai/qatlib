/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Numerator
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The argument of the inverse hyperbolic cosine
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

namespace Cubic

variable {P : Cubic} {a b x : ℝ}

/-- Ratio of the cubic ordinate to the height on the semicircle. -/
def ratio (P : Cubic) (x : ℝ) := P.value x / √(arc x)

/-- Derivative of the polynomial with the stipulated coefficients. -/
theorem value_deriv (P : Cubic) (x : ℝ) :
    HasDerivAt P.value (P.slope x) x := by
  have ht := hasDerivAt_id' x
  convert ((((ht.pow 3).const_mul P.A).add ((ht.pow 2).const_mul P.B)).add
    (ht.const_mul P.C)).add_const P.D using 1
  · rfl
  norm_num [slope]
  ring

/-- The ratio is differentiable throughout the open spin interval. -/
theorem ratio_deriv (P : Cubic) (hx : 0 < arc x) :
    HasDerivAt P.ratio (P.numerator x/(2*arc x*√(arc x))) x := by
  have ht := hasDerivAt_id' x
  have hv : HasDerivAt arc (1-2*x) x := by
    convert ht.mul (ht.const_sub 1) using 1
    · rfl
    ring
  have hs := (sqrt_pos.mpr hx).ne'
  have hh := (P.value_deriv x).div (hv.sqrt hx.ne') hs
  convert hh using 1
  · rfl
  rw [sq_sqrt hx.le,numerator]
  field_simp
  rw [sq_sqrt hx.le]

/-- The radicand in the derivative of arcosh has a known square root. -/
theorem ratio_sq (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (hp : 0 < P.A) (hk : 0 < P.secant a b) (hx : 0 < arc x) :
    P.ratio x^2-1 = (-pair a b x*P.radius a b x/√(arc x))^2 := by
  rw [ratio,div_pow,div_pow,sq_sqrt hx.le,mul_pow,neg_sq,radius,sq_sqrt (residual_pos hp hk x).le,
    ← factor hab ha hb x,sub_div,div_self hx.ne']

/-- The ratio is strictly larger than one between the contacts when
the cubic stays nonnegative. -/
theorem strict (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (hp : 0 < P.A) (hk : 0 < P.secant a b) (hx : 0 < arc x)
    (ht : x ∈ Set.Ioo a b) (hv : 0 ≤ P.value x) : 1 < P.ratio x := by
  have hy : pair a b x < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr ht.1) (sub_neg.mpr ht.2)
  have hz : 0 < -pair a b x*P.radius a b x/√(arc x) :=
    div_pos (mul_pos (neg_pos.mpr hy) (radius_pos hp hk x)) (sqrt_pos.mpr hx)
  have he := ratio_sq hab ha hb hp hk hx
  have hu : 0 ≤ P.ratio x := div_nonneg hv (sqrt_nonneg _)
  nlinarith only [he,hu,sq_pos_of_pos hz]

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
