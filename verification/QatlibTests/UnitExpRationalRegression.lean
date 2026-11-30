/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.FloatBounds.UnitExp.QuadraticPower

/-!
# Consumer checks for rational unit exponentials

These checks use an input with a nonzero quarter rotation and remainder,
a perturbed input, and an interior Poisson grid point.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.FloatBounds.UnitExp

example : 0 < Real.pi - (dyadicPi : ℝ) ∧ Real.pi - (dyadicPi : ℝ) < 2 / 10 ^ 16 :=
  dyadic_pi_deficit

example : quarterIndex (3 / 16) = 1 ∧ reducedTurns (3 / 16) = -1 / 16 := by
  decide +kernel

example : quarterIndex (-3 / 16) = -1 ∧ reducedTurns (-3 / 16) = 1 / 16 := by
  decide +kernel

example : ‖phase (2 * Real.pi * ((3 / 16 : ℚ) : ℝ)) -
    toComplex (approxTurns (3 / 16))‖ < 1 / 10 ^ 16 :=
  approx_turns_error _

example : ‖phase (2 * Real.pi * ((3 / 16 : ℝ) + 1 / 10 ^ 15)) -
    toComplex (approxTurns (3 / 16))‖ < 8 / 10 ^ 15 := by
  have h := approx_turns_formed_error (1 / 10 ^ 15)
    (x := (3 / 16 : ℝ) + 1 / 10 ^ 15) (stored := 3 / 16) (by norm_num)
  exact h.trans (by norm_num)

example : approxRadians 1 2 = (5 / 16, 3 / 4) := by
  decide +kernel

example : |Real.sin (Real.pi * 3 / (2 * 8)) - (toComplex (approxPoissonGrid 3 8 256)).im| ≤
    4 / 256 + 1 / 10 ^ 16 := by
  have h := approx_poisson_grid_error 256 (by decide) (j := 3) (M := 8)
    (by decide) (by decide)
  have hi := (Complex.abs_im_le_norm _).trans h
  simpa only [Complex.sub_im, phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
    Nat.cast_ofNat] using hi
