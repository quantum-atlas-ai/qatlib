/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Algebra.FormalLie.BchSeries.FormalExponential
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Homogeneous Baker–Campbell–Hausdorff coefficients

The central formal parameter records total degree in the ordered exponential product.
The logarithm exponentiates back to that product. The linear and quadratic terms are
the generator sum and half the ordered commutator. The construction applies to
associative rational algebras, including universal enveloping algebras, and uses
no analytic convergence or norm estimate.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Qatlib.Foundations.FormalLie.BchSeries

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The exponential of a degree-one generator `t X` in the central parameter `t`. -/
def generatorExp (X : A) : PowerSeries A :=
  PowerSeries.mk fun n => (n.factorial : ℚ)⁻¹ • X ^ n

/-- The degree `n` generator exponential coefficient is `X^n / n!`. -/
@[simp] theorem coeff_generatorExp (X : A) (n : ℕ) :
    PowerSeries.coeff n (generatorExp X) = (n.factorial : ℚ)⁻¹ • X ^ n := by
  simp only [generatorExp, PowerSeries.coeff_mk]

/-- A generator exponential has unit constant term. -/
@[simp] theorem constantCoeff_generatorExp (X : A) : (generatorExp X).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_generatorExp]
  simp

/-- A degree-one generator produces the corresponding homogeneous exponential series. -/
theorem formal_exp_monomial (X : A) : formalExp (PowerSeries.monomial 1 X) = generatorExp X := by
  have hp (r : ℕ) : (PowerSeries.monomial 1 X : PowerSeries A) ^ r =
      PowerSeries.monomial r (X ^ r) := by
    induction r with
    | zero => simp [PowerSeries.monomial_zero_eq_C_apply]
    | succ r ih => rw [pow_succ, ih, PowerSeries.monomial_mul_monomial, pow_succ]
  apply PowerSeries.ext
  intro n
  rw [coeff_generatorExp]
  simp only [formalExp, PowerSeries.coeff_mk, hp, PowerSeries.coeff_monomial,
    smul_ite_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, ite_true]

/-- The logarithm of the ordered product of generator exponentials. -/
def wordBch (xs : List A) : PowerSeries A := formalLog (xs.map generatorExp).prod

/-- Exponentiating the word logarithm recovers the ordered exponential product. -/
theorem formal_exp_wordBch (xs : List A) :
    formalExp (wordBch xs) = (xs.map generatorExp).prod := by
  apply formal_exp_log
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The BCH series of two elements in their given order. -/
def bch (X Y : A) : PowerSeries A := wordBch [X, Y]

/-- BCH is the formal logarithm of the product `exp(t X) exp(t Y)`. -/
theorem bch_eq_formal_log (X Y : A) : bch X Y = formalLog (generatorExp X * generatorExp Y) := by
  simp [bch, wordBch]

/-- The BCH exponential identity in the degree-completed associative algebra. -/
theorem formal_exp_bch (X Y : A) :
    formalExp (bch X Y) = generatorExp X * generatorExp Y := by
  simpa [bch] using formal_exp_wordBch [X, Y]

/-- BCH has zero constant coefficient. -/
@[simp] theorem constantCoeff_bch (X Y : A) : (bch X Y).constantCoeff = 0 := by
  rw [bch_eq_formal_log, constantCoeff_formalLog]

omit [Algebra ℚ A] in
/-- The linear Cauchy coefficient in the order appropriate for a noncommutative algebra. -/
private theorem coeff_one_mul (u v : PowerSeries A) : PowerSeries.coeff 1 (u * v) =
    u.constantCoeff * PowerSeries.coeff 1 v + PowerSeries.coeff 1 u * v.constantCoeff := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff]

/-- The linear BCH term is the sum of the two generators. -/
theorem coeff_one_bch (X Y : A) : PowerSeries.coeff 1 (bch X Y) = X + Y := by
  rw [bch_eq_formal_log, coeff_formalLog]
  simp [coeff_one_mul, PowerSeries.coeff_one, add_comm]

/-- The quadratic BCH term is half the commutator in the order of the exponential product. -/
theorem coeff_two_bch (X Y : A) :
    PowerSeries.coeff 2 (bch X Y) = (1 / 2 : ℚ) • (X * Y - Y * X) := by
  let f := generatorExp X * generatorExp Y
  have h₀ : (f - 1).constantCoeff = 0 := by simp [f]
  have h₁ : PowerSeries.coeff 1 (f - 1) = X + Y := by
    simp [f, coeff_one_mul, PowerSeries.coeff_one, add_comm]
  have h₂ (u v : PowerSeries A) : PowerSeries.coeff 2 (u * v) =
      u.constantCoeff * PowerSeries.coeff 2 v + PowerSeries.coeff 1 u * PowerSeries.coeff 1 v +
        PowerSeries.coeff 2 u * v.constantCoeff := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff]
  rw [bch_eq_formal_log, coeff_formalLog]
  change (∑ k ∈ Finset.range 2, ((-1 : ℚ) ^ k / (k + 1)) •
    PowerSeries.coeff 2 ((f - 1) ^ (k + 1))) = _
  have h₂f : PowerSeries.coeff 2 (f - 1) =
      (1 / 2 : ℚ) • (Y * Y) + X * Y + (1 / 2 : ℚ) • (X * X) := by
    rw [map_sub, h₂]
    norm_num [f, h₂, PowerSeries.coeff_one, pow_two]
  have hsquare : PowerSeries.coeff 2 ((f - 1) ^ 2) = (X + Y) * (X + Y) := by
    rw [pow_two, h₂, h₀, h₁, zero_mul, mul_zero, zero_add, add_zero]
  norm_num [Finset.sum_range_succ, h₂f, hsquare, add_mul, mul_add]
  module

end Qatlib.Foundations.FormalLie.BchSeries
