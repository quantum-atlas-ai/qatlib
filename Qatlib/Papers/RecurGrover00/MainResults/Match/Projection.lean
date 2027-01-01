/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Written.Polar

@[expose] public section

/-!
# Gauge-invariant lower estimate for a phase-aligned envelope
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Match

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

/-- Simultaneous rotation of the two coordinates does not affect the score. -/
theorem rotate (x y z : ℂ) (hz : ‖z‖ = 1) : score (z*x) (z*y) = score x y := by
  rw [score,score,← mul_add,← mul_sub,norm_mul,norm_mul,hz,one_mul,one_mul]

/-- A real first coordinate guarantees at least the sum of its square
and the square of the imaginary part of the second coordinate. -/
theorem projected (x : ℝ) (v : ℂ) :
    x^2 + v.im^2 ≤ score (x:ℂ) v := by
  have h := Complex.re_le_norm ((x:ℂ)^2 - v^2)
  rw [score_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.sq_norm v,Complex.normSq_apply]
  rw [Complex.sub_re,pow_two,pow_two,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im] at h
  simp only [← sq] at h
  linarith

/-- Removing the marked phase turns the marked component into a real number. -/
theorem real_axis (w : ℝ) (x : ℂ) :
    phase (-x.arg) * scale w x = ((sqrt w * ‖x‖:ℝ):ℂ) := by
  have he : (‖x‖:ℂ)*phase x.arg = x := by
    rw [phase,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]
  rw [scale,Complex.ofReal_mul]
  have hh : phase (-x.arg)*x = ‖x‖ := by
    calc
      _ = phase (-x.arg)*((‖x‖:ℂ)*phase x.arg) := by rw [he]
      _ = _ := by rw [mul_left_comm, mul_comm (phase (-x.arg)),opposite,mul_one]
  rw [mul_left_comm,hh]

/-- Under the paper's angle adjustment, the rotated leading unmarked
amplitude lies on the negative imaginary axis. -/
theorem imaginary_axis (w : ℝ) (x y : ℂ) (h : relative β x y = 0) :
    phase (-x.arg) * lead β w y = -Complex.I * ((sqrt (1-w)*‖y‖:ℝ):ℂ) := by
  have he : (‖y‖:ℂ)*phase y.arg = y := by
    rw [phase,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]
  have hh : phase (-x.arg) * phase (-(β/2)) * phase y.arg = -Complex.I := by
    unfold relative at h
    rw [← phase_add,← phase_add,show -x.arg + -(β/2) + y.arg = -(pi/2) by linarith,
      cartesian,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
    simp
  rw [lead,scale,Complex.ofReal_mul,← hh]
  conv_lhs => rhs; rhs; rhs; rw [← he]
  ring

end Qatlib.Papers.RecurGrover00.MainResults.Match
