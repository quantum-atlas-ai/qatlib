/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Secant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive quadratic remains after cancelling the two double roots
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

namespace Cubic

variable {P : Cubic} {a b : ℝ}

/-- Quadratic factor after the double roots are removed. -/
def residual (P : Cubic) (a b x : ℝ) := P.axis a b x^2+2*P.A*P.secant a b

/-- Exact factorization of a sextic with two contacts with the semicircle. -/
theorem factor (hab : a < b) (ha : P.Contact a) (hb : P.Contact b) (x : ℝ) :
    P.value x^2-arc x = pair a b x^2*P.residual a b x := by
  obtain ⟨hs,hp⟩ := tangency hab ha hb
  have he : 2*P.axis a b x*P.chord a b x+(P.secant a b^2+1)
      = 2*P.A*P.secant a b*pair a b x := by
    unfold axis chord pair
    linear_combination x*hs + hp
  rw [P.divide a b x,residual]
  linear_combination remainder hab ha hb x + pair a b x*he

/-- With positive leading coefficient and positive secant the quadratic
factor is strictly positive on the whole real line. -/
theorem residual_pos (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    0 < P.residual a b x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

/-- The square root of the quadratic. -/
def radius (P : Cubic) (a b x : ℝ) := √(P.residual a b x)

/-- Exact square of the root used by the primitive. -/
theorem radius_sq (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    P.radius a b x ^2 = P.axis a b x^2+2*P.A*P.secant a b :=
  sq_sqrt (residual_pos hp hk x).le

/-- Strict separation from the corresponding linear function. -/
theorem radius_gt (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    |P.axis a b x| < P.radius a b x := by
  rw [radius,Real.lt_sqrt (abs_nonneg _),sq_abs,residual]
  exact lt_add_of_pos_right _ (by positivity)

/-- The square root is everywhere positive. -/
theorem radius_pos (hp : 0 < P.A) (hk : 0 < P.secant a b) (x : ℝ) :
    0 < P.radius a b x := lt_of_le_of_lt (abs_nonneg _) (radius_gt hp hk x)

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
