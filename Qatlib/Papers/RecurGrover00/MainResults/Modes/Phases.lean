/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Word.Preparation

@[expose] public section

/-!
# Phase arithmetic in the sign convention of the paper
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

open Word
open Real (pi sqrt)

/-- Addition of angles composes phase factors. -/
theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  rw [phase, phase, phase, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Opposite phases cancel. -/
theorem opposite (a : ℝ) : phase a * phase (-a) = 1 := by
  rw [← phase_add, add_neg_cancel]
  simp [phase]

/-- A constant phase ramp raised to a natural power. -/
theorem ramp (a : ℝ) (t : ℕ) : phase a ^ t = phase (a*t) := by
  rw [phase, phase, exp_I_pow, Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm (a : ℂ)]

/-- Cartesian representation of a unit phase. -/
theorem cartesian (a : ℝ) :
    phase a = (Real.cos a : ℂ) + Real.sin a * Complex.I := by
  rw [phase, mul_comm, Complex.exp_ofReal_mul_I]

/-- The phase sum gives the trace factor. -/
theorem phase_sum (a : ℝ) : phase a + phase (-a) = 2 * Real.cos a := by
  rw [cartesian, cartesian, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- The phase difference gives the gap factor. -/
theorem phase_gap (a : ℝ) : phase a - phase (-a) = 2 * Complex.I * Real.sin a := by
  rw [cartesian, cartesian, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- A principal half-sum expands to the corresponding pair of phase terms. -/
theorem shifted (u v : ℝ) :
    2 * phase u * Real.cos v = phase (u+v) + phase (u-v) := by
  rw [sub_eq_add_neg, phase_add, phase_add, ← mul_add, phase_sum]
  ring

/-- The global sign of both eigenvalues is a half turn. -/
theorem half_turn (a : ℝ) : phase (pi+a) = -phase a := by
  rw [phase_add, cartesian pi]
  simp

end Qatlib.Papers.RecurGrover00.MainResults.Modes
