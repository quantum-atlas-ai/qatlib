/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Time

@[expose] public section

/-!
# Reading the printed common-angle approximations as functions of the initial data
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Written

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- The unscaled leading term as printed on p. 6. -/
def printed (β : ℝ) (y : ℂ) : ℂ := Complex.I * y * phase ((pi-β)/2)

/-- The leading right hand side of (4.16), prior to the remainder. -/
def rhs16 (R β w : ℝ) (x y : ℂ) : ℝ :=
  R + score (scale w x) (printed β y)

/-- Leading expression of (4.17) after applying the identity above that equation. -/
def rhs17 (R β w : ℝ) (x y : ℂ) : ℝ :=
  R + score (scale w x) (lead β w y)

/-- The extra imaginary factor makes the leading term in (4.15) negative.
The exact mode sum in this phase convention has the opposite sign. -/
theorem negative (β : ℝ) (y : ℂ) : printed β y = -(phase (-(β/2))*y) := by
  rw [printed, show (pi-β)/2 = pi/2 + -(β/2) by ring,phase_add,cartesian (pi/2),
    Real.sin_pi_div_two,Real.cos_pi_div_two,Complex.ofReal_one,Complex.ofReal_zero]
  linear_combination (phase (-(β/2))*y)*Complex.I_sq

/-- Swapping and negating the two complex combinations does not affect the envelope. -/
theorem even (x v : ℂ) : score x (-v) = score x v := by
  rw [score_eq,score_eq,norm_neg,neg_sq]

/-- Equation (4.16) therefore uses the unweighted transfer phase up to sign. -/
theorem expression16 (R β w : ℝ) (x y : ℂ) :
    rhs16 R β w x y = R + score (scale w x) (phase (-(β/2))*y) := by
  rw [rhs16,negative,even]

/-- The second leading expression uses the factor √(1−w). -/
theorem expression17 (R β w : ℝ) (x y : ℂ) :
    rhs17 R β w x y =
      R + score (scale w x) (printed β (scale (1-w) y)) := by
  rw [negative,even]
  rfl

end Qatlib.Papers.RecurGrover00.MainResults.Written
