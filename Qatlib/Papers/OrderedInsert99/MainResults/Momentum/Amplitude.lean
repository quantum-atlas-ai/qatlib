/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# From changes of Fourier basis to the sine denominator query
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Momentum

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)

variable {n k j : ℕ}



theorem exponential (p q : Idx n) :
    ratio p q = exp (2 * (momAngle n p q:ℂ) * I) := by
  unfold ratio tiMomentumRoot primRoot momAngle
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem sine_factor (a : ℝ) :
    I * exp ((-a:ℝ) * I) * (1 - exp (2 * (a:ℂ) * I)) = 2 * (Real.sin a:ℂ) := by
  rw [Complex.ofReal_neg, mul_sub, mul_one, mul_assoc I, ← Complex.exp_add,
    show -(a:ℂ)*I + 2*a*I = a*I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  linear_combination -2 * Complex.sin a * Complex.I_sq

variable [NeZero n]

theorem sine_ne (p q : Idx n) (h : p.val%2 ≠ q.val%2) :
    (Real.sin (momAngle n p q):ℂ) ≠ 0 := by
  intro hs
  have ht := sine_factor (momAngle n p q)
  rw [← exponential p q, hs, mul_zero] at ht
  have hpq : p ≠ q := by rintro rfl; exact h rfl
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
    (sub_ne_zero.mpr (separation p q hpq).symm) ht

theorem change_basis (p q : Idx n) (h : p.val%2 ≠ q.val%2) :
    queryAmp n p q = overlap p q := by
  have ho : (p.val+q.val)%2 = 1 := by omega
  have hpq : p ≠ q := by rintro rfl; exact h rfl
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  rw [queryAmp, ite_eq_left ho, cross p q h]
  have hf := sine_factor (momAngle n p q)
  rw [← exponential] at hf
  have hs := sine_ne p q h
  have hd := sub_ne_zero.mpr (separation p q hpq).symm
  field_simp
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hf

/-- Each nonzero-parity entry has the same real part. -/
theorem real_part (p q : Idx n) (h : p.val%2 ≠ q.val%2) :
    (queryAmp n p q).re = (n:ℝ)⁻¹ := by
  have ho : (p.val+q.val)%2 = 1 := by omega
  have hs : Real.sin (momAngle n p q) ≠ 0 := by exact_mod_cast sine_ne p q h
  rw [queryAmp, ite_eq_left ho, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.div_ofReal_re, Complex.mul_re, Complex.exp_ofReal_mul_I_im,
    Complex.I_re, Complex.I_im, Real.sin_neg]
  simp only [zero_mul, one_mul, zero_sub, neg_neg]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
