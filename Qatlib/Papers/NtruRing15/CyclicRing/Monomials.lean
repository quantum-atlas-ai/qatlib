/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# The cyclic coefficient ring

[Fluhrer2015], Section 3, p. 2, uses the quotient of the polynomial
ring modulo the coefficient modulus and the relation X^N = 1.
Here the coefficient modulus is a parameter and reducing exponents
does not require a prime cycle length or field coefficients.
This algebraic model covers the public coefficient representation.

* [Fluhrer, 2015](https://eprint.iacr.org/2015/676)
-/

namespace Qatlib.Papers.NtruRing15

open Polynomial
open scoped BigOperators

/-- The NTRU cyclic-polynomial quotient with coefficient modulus `q`. -/
abbrev CyclicRing (q n : ℕ) :=
  AdjoinRoot ((X : Polynomial (ZMod q)) ^ n - 1)

/-- The class of the polynomial variable in the quotient. -/
noncomputable def cyclicX (q n : ℕ) : CyclicRing q n :=
  AdjoinRoot.root ((X : Polynomial (ZMod q)) ^ n - 1)

/-- The defining polynomial makes one full shift act as the identity. -/
theorem cyclic_x_pow_period (q n : ℕ) : cyclicX q n ^ n = 1 := by
  let f := (X : Polynomial (ZMod q)) ^ n - 1
  have h := AdjoinRoot.mk_self (f := f)
  rw [show f = (X : Polynomial (ZMod q)) ^ n - 1 by rfl, map_sub, map_pow, map_one,
    AdjoinRoot.mk_X] at h
  exact sub_eq_zero.mp h

/-- The class of a monomial only depends on the residue of its exponent. -/
theorem cyclic_x_pow_mod (q n e : ℕ) : cyclicX q n ^ e = cyclicX q n ^ (e % n) := by
  calc
    cyclicX q n ^ e = cyclicX q n ^ (e % n + n * (e / n)) :=
      congrArg (fun k => cyclicX q n ^ k) (Nat.mod_add_div e n).symm
    _ = cyclicX q n ^ (e % n) := by simp [pow_add, pow_mul, cyclic_x_pow_period]

/-- Products of two monomial classes wrap their exponent at the cycle length. -/
theorem cyclic_monomial_mul (q n a b : ℕ) :
    cyclicX q n ^ a * cyclicX q n ^ b = cyclicX q n ^ ((a + b) % n) := by
  rw [← pow_add, cyclic_x_pow_mod]

/-- Embed a coefficient as a constant in the cyclic polynomial quotient. -/
noncomputable def constant (n : ℕ) {q : ℕ} (c : ZMod q) : CyclicRing q n :=
  AdjoinRoot.of ((X : Polynomial (ZMod q)) ^ n - 1) c

/-- Evaluate a full cyclic coefficient vector in the quotient. -/
noncomputable def ofCoefficients {q n : ℕ} (a : Fin n → ZMod q) : CyclicRing q n :=
  ∑ i, constant n (a i) * cyclicX q n ^ i.val

/-- Multiplication is cyclic convolution, with each coefficient product routed to its residue. -/
theorem coefficients_mul_wrap {q n : ℕ} (a b : Fin n → ZMod q) :
    ofCoefficients a * ofCoefficients b =
      ∑ i, ∑ j, constant n (a i * b j) * cyclicX q n ^ ((i.val + j.val) % n) := by
  classical
  unfold ofCoefficients
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show constant n (a i * b j) = constant n (a i) * constant n (b j) from
    map_mul _ _ _, ← cyclic_monomial_mul q n i.val j.val]
  ac_rfl

end Qatlib.Papers.NtruRing15
