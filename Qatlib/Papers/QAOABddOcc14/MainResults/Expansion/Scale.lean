/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Odd
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# From even moments to the explicit constant nine in Equation (34)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Expansion

open scoped BigOperators Nat

variable {n k D : ℕ}

open Moments Readout
variable {p : Triple n} {A : E3Instance n}

/-- The exponential series supplies the factorial comparison without
requiring an asymptotic form of Stirling's formula. -/
theorem factorial (r : ℕ) :
    (r:ℝ)^r / (r ! : ℝ) ≤ Real.exp 1 ^ r := by
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.pow_div_factorial_le_exp (r:ℝ) (Nat.cast_nonneg _) _

/-- The real constant in (34) works for all positive degree parameters. -/
theorem radius_le (hD : 0 < D) :
    Real.exp 1 * radius D ≤ 9 * Real.sqrt D := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have he : Real.exp 1 ≤ 11/4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hr : 0 ≤ radius D := (radius_pos D).le
  calc
    _ ≤ 11/4 * radius D := mul_le_mul_of_nonneg_right he hr
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,radius,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      linarith

/-- Factorial-weighted absolute moment of the true phase difference. -/
theorem bound (hp : p ∈ presentTriples A) (hb : A.BoundedOccurrence D) (hD : 0 < D)
    {r : ℕ} (hr : Odd r) (γ : ℝ) :
    (𝔼 x : Basis n, |γ * changeAt A p x|^r / (r ! : ℝ)) ≤
      (9 * Real.sqrt D * |γ|)^r := by
  conv => lhs; arg 2; ext x; rw [abs_mul,mul_pow]
  rw [← Finset.expect_div,← Finset.mul_expect]
  calc
    _ ≤ (|γ|^r * ((r:ℝ)*radius D)^r)/(r ! : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (odd_bound hp hb hr)
        (by positivity)) (by positivity)
    _ = ((r:ℝ)^r / (r ! : ℝ)) * (radius D * |γ|)^r := by
      rw [mul_pow,mul_pow];ring
    _ ≤ Real.exp 1 ^ r * (radius D * |γ|)^r :=
      mul_le_mul_of_nonneg_right (factorial _) (pow_nonneg (mul_nonneg
        (radius_pos _).le (abs_nonneg _)) _)
    _ ≤ _ := by
      rw [← mul_pow,← mul_assoc]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (radius_pos _).le) (abs_nonneg _)) (mul_le_mul_of_nonneg_right
          (radius_le hD) (abs_nonneg _)) _

end Qatlib.Papers.QAOABddOcc14.MainResults.Expansion
