/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Clearing the imaginary quadratic denominator by integer arithmetic

If M θ² = 1 then (M i j θ)² is the integer −M j². Its real powers
therefore have a two-step integer recurrence.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial Complex

/-- Imaginary frequency associated with the real angle θ. -/
def ray (θ : ℝ) (j : ℕ) : ℂ := ((j * θ : ℝ) : ℂ) * I

/-- Squaring the imaginary frequency introduces only the denominator M. -/
theorem quadratic {M : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1) (j : ℕ) :
    (M : ℂ) * ray θ j ^ 2 = -(j : ℂ)^2 := by
  have e : (M : ℂ) * (θ : ℂ)^2 = 1 := by exact_mod_cast hm
  rw [ray, mul_pow, I_sq, ofReal_mul, ofReal_natCast, mul_pow]
  linear_combination -(j : ℂ)^2 * e

/-- Real part of a power after scaling each linear argument by M. -/
def power (M j : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k + 2 => (-(M : ℤ) * j^2) * power M j k

/-- An integer recurrence replaces all arithmetic with imaginary arguments. -/
theorem power_eq {M : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1) (j k : ℕ) :
    (power M j k : ℝ) = (((M : ℂ) * ray θ j)^k).re := by
  induction k using Nat.twoStepInduction with
  | zero => simp [power]
  | one => simp [power, ray]
  | more k ih _ =>
    have e : ((M : ℂ) * ray θ j)^2 = ((-(M : ℝ) * j^2 : ℝ) : ℂ) := by
      rw [mul_pow, sq (M : ℂ), mul_assoc, quadratic hm]
      push_cast
      ring
    rw [power, pow_add, e, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    push_cast
    rw [ih, mul_comm]

/-- Integer evaluation of the real part of a polynomial at a frequency.
The same exponent d is used for all polynomials in a comparison. -/
def clear (M d j : ℕ) (q : ℤ[X]) : ℤ :=
  ∑ k ∈ Finset.range (d+1), q.coeff k * (M : ℤ)^(d-k) * power M j k

private theorem clear_term {M : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1)
    (j : ℕ) (v : ℤ) {d k : ℕ} (hk : k ≤ d) :
    (v : ℝ) * (M : ℝ)^(d-k) * power M j k =
      (M : ℝ)^d * ((v : ℂ) * ray θ j^k).re := by
  rw [power_eq hm, mul_pow]
  have e : ((M : ℂ)^k * ray θ j^k).re = (M : ℝ)^k * (ray θ j^k).re := by
    rw [← ofReal_natCast, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [e, show ((v : ℂ) * ray θ j^k).re = (v : ℝ) * (ray θ j^k).re by
    rw [← ofReal_intCast, mul_re]; simp]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hk, pow_add]
  ring

/-- The exact integer computation is the true real part multiplied by Mᵈ. -/
theorem clear_eq {M d : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1)
    (j : ℕ) {q : ℤ[X]} (hd : q.natDegree ≤ d) :
    (clear M d j q : ℝ) = (M : ℝ)^d * (aeval (ray θ j) q).re := by
  have h : aeval (ray θ j) q =
      ∑ k ∈ Finset.range (d+1), (q.coeff k : ℂ) * ray θ j^k := by
    have e := congrArg (aeval (ray θ j)) (q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd))
    simpa using e
  rw [h, re_sum, Finset.mul_sum, clear, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  exact clear_term hm _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- The complex exponential has precisely the requested trigonometric real part. -/
theorem ray_cos (θ : ℝ) (j : ℕ) : (exp (ray θ j)).re = Real.cos (j * θ) := by
  simp [ray, Complex.exp_re]

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
