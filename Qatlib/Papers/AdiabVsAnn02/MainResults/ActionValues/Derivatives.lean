/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the square root and the two logarithms
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

namespace Cubic

variable {P : Cubic} {a b x : ℝ}

/-- Derivative of the positive square root. -/
theorem radius_deriv (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    HasDerivAt (P.radius a b) (P.A*P.axis a b x/P.radius a b x) x := by
  have ht : HasDerivAt (P.axis a b) P.A x := by
    simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul P.A).add_const (P.bend a b)
  have hh := ((ht.pow 2).add_const (2*P.A*P.secant a b)).sqrt (residual_pos hp hk x).ne'
  convert hh using 1
  · rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,show 2-1 = (1:ℕ) by decide,pow_one]
  change P.A*P.axis a b x/P.radius a b x =
    2*P.axis a b x*P.A/(2*P.radius a b x)
  have hr := (radius_pos hp hk x).ne'
  field_simp

/-- The first logarithm has a constant numerator after differentiation. -/
theorem long_deriv (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    HasDerivAt (fun u => log (P.long a b u)) (P.A/P.radius a b x) x := by
  have ht : HasDerivAt (P.axis a b) P.A x := by
    simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul P.A).add_const (P.bend a b)
  have hh := (radius_deriv hp hk x).add ht
  convert hh.log (long_pos hp hk x).ne' using 1
  · rfl
  have hr := (radius_pos hp hk x).ne'
  have hz := (long_pos hp hk x).ne'
  change P.A/P.radius a b x = (P.A*P.axis a b x/P.radius a b x+P.A)/P.long a b x
  field_simp
  unfold long
  ring

private theorem mixed_deriv (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    HasDerivAt (P.mixed a b) (P.radius a b 1*(P.A*P.axis a b x/P.radius a b x)+
      P.axis a b 1*P.A) x := by
  have ht : HasDerivAt (P.axis a b) P.A x := by
    simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul P.A).add_const (P.bend a b)
  exact (((radius_deriv hp hk x).const_mul (P.radius a b 1)).add
    (ht.const_mul (P.axis a b 1))).add_const _

/-- The derivative of the second logarithm is a simple reciprocal
times the value of the square root at one. -/
theorem short_deriv (hp : 0 < P.A) (hk : 0 < P.secant a b) (hx : x < 1) :
    HasDerivAt (fun u => log (P.short a b u))
      (P.radius a b 1/((1-x)*P.radius a b x)) x := by
  have hr := (radius_pos hp hk x).ne'
  have hz := (sub_pos.mpr hx).ne'
  have hm := (mixed_pos hp hk x).ne'
  have hh := (mixed_deriv hp hk x).div ((hasDerivAt_id' x).const_sub 1) hz
  convert hh.log (short_pos hp hk hx).ne' using 1
  · rfl
  simp only [Pi.div_apply]
  field_simp
  linarith only [mixed_eq hp hk x]

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
