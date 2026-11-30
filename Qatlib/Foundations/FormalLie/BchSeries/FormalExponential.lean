/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Formal exponential and logarithm in a rational associative algebra

The degree filtration on power series makes the exponential of a series with zero
constant term and the logarithm of a series with constant term one coefficientwise
finite. Interpolation of natural powers by binomial polynomials proves that the
exponential recovers the original series from its logarithm. The coefficient
algebra need not be commutative or carry a norm.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Qatlib.Foundations.FormalLie.BchSeries

open scoped BigOperators

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The formal exponential, evaluated degree by degree on a series of positive order. -/
def formalExp (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => ∑ r ∈ Finset.range (n + 1),
    (r.factorial : ℚ)⁻¹ • PowerSeries.coeff n (f ^ r)

/-- The formal logarithm around one, evaluated degree by degree. -/
def formalLog (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range n,
    ((-1 : ℚ) ^ k / (k + 1)) • PowerSeries.coeff n ((f - 1) ^ (k + 1))

/-- The degree `n` logarithm is the alternating expansion of `log(1 + (f - 1))` through
power `n`. Higher powers vanish in degree `n` when `f` has constant coefficient one. -/
theorem coeff_formalLog (f : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (formalLog f) = ∑ k ∈ Finset.range n,
      ((-1 : ℚ) ^ k / (k + 1)) • PowerSeries.coeff n ((f - 1) ^ (k + 1)) := by
  simp only [formalLog, PowerSeries.coeff_mk]

/-- The logarithm has zero constant term. -/
@[simp] theorem constantCoeff_formalLog (f : PowerSeries A) : (formalLog f).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_formalLog]
  simp

omit [Algebra ℚ A] in
/-- A positive-order series raised to the `k`th power vanishes below degree `k`. -/
theorem coeff_pow_of_lt (f : PowerSeries A) (hf : f.constantCoeff = 0) {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (f ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order n <| lt_of_lt_of_le (by exact_mod_cast h)
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf)

/-- A rational polynomial giving the binomial coefficient at each natural argument. -/
private def binomialPolynomial (k : ℕ) : Polynomial ℚ :=
  (k.factorial : ℚ)⁻¹ • descPochhammer ℚ k

/-- Evaluation of the binomial polynomial gives the usual natural binomial coefficient. -/
private theorem binomial_polynomial_eval (k q : ℕ) :
    (binomialPolynomial k).eval (q : ℚ) = (q.choose k : ℚ) := by
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [binomialPolynomial, Polynomial.eval_smul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, smul_eq_mul]
  field_simp

/-- The linear binomial-polynomial coefficient supplies the signed logarithm weight. -/
private theorem binomial_polynomial_linear (k : ℕ) :
    (binomialPolynomial (k + 1)).coeff 1 = (-1 : ℚ) ^ k / (k + 1) := by
  have hdesc : ∀ j : ℕ, (descPochhammer ℚ (j + 1)).coeff 1 =
      (-1 : ℚ) ^ j * (j.factorial : ℚ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hz : (descPochhammer ℚ (j + 1)).coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          exact descPochhammer_ne_zero_eval_zero ℚ (by omega)
        rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
          hz, Polynomial.coeff_mul_natCast, ih, Nat.factorial_succ, Nat.cast_mul,
          pow_succ, Nat.cast_add, Nat.cast_one]
        ring
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hpos : (k : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [binomialPolynomial, Polynomial.coeff_smul, hdesc, smul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Newton interpolation of the degree `n` power-series coefficient as a polynomial in the exponent. -/
private def powerPolynomial (f : PowerSeries A) (n : ℕ) : Polynomial A :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (PowerSeries.coeff n ((f - 1) ^ k)) *
    (binomialPolynomial k).map (algebraMap ℚ A)

omit [Algebra ℚ A] in
/-- Natural arguments commute with every coefficient, so their polynomial evaluation is multiplicative. -/
private theorem eval_mul_nat (p q : Polynomial A) (n : ℕ) :
    (p * q).eval (n : A) = p.eval (n : A) * q.eval (n : A) :=
  Polynomial.eval₂_mul_noncomm (RingHom.id A) (n : A) fun k =>
    (Nat.cast_commute n (q.coeff k)).symm

/-- Natural evaluation of the Newton polynomial recovers the coefficient of an ordinary power. -/
private theorem powerPolynomial_eval (f : PowerSeries A) (hf : f.constantCoeff = 1) (n q : ℕ) :
    (powerPolynomial f n).eval (q : A) = PowerSeries.coeff n (f ^ q) := by
  have hz : (f - 1).constantCoeff = 0 := by simp [hf]
  have hmap (p : Polynomial ℚ) :
      (p.map (algebraMap ℚ A)).eval (q : A) = algebraMap ℚ A (p.eval (q : ℚ)) := by
    rw [Polynomial.eval_map]
    simpa only [map_natCast] using (Polynomial.eval₂_at_apply (p := p) (algebraMap ℚ A) (q : ℚ))
  have hp : f ^ q = ∑ j ∈ Finset.range (q + 1), q.choose j • (f - 1) ^ j := by
    simpa only [sub_add_cancel, one_pow, mul_one, nsmul_eq_mul'] using
      ((Commute.one_right (f - 1)).add_pow q)
  rw [hp, map_sum]
  simp only [map_nsmul]
  simp only [powerPolynomial, Polynomial.eval_finsetSum, eval_mul_nat, Polynomial.eval_C,
    hmap, binomial_polynomial_eval, map_natCast, nsmul_eq_mul']
  rcases le_total n q with h | h
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hj' : n < j := by simp only [Finset.mem_range] at hj; omega
    simp [coeff_pow_of_lt (f - 1) hz hj']
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hj' : q < j := by simp only [Finset.mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hj']

/-- The constant term in the exponent variable encodes the unit series. -/
private theorem powerPolynomial_zero (f : PowerSeries A) (hf : f.constantCoeff = 1) (n : ℕ) :
    (powerPolynomial f n).coeff 0 = PowerSeries.coeff n (1 : PowerSeries A) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa only [Nat.cast_zero, pow_zero] using powerPolynomial_eval f hf n 0

/-- The linear term in the exponent variable is the formal logarithm coefficient. -/
private theorem power_polynomial_linear (f : PowerSeries A) (n : ℕ) :
    (powerPolynomial f n).coeff 1 = PowerSeries.coeff n (formalLog f) := by
  rw [coeff_formalLog]
  simp only [powerPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_map]
  rw [Finset.sum_range_succ']
  have hzero : (binomialPolynomial 0).coeff 1 = 0 := by
    simp [binomialPolynomial, Polynomial.coeff_one]
  simp only [hzero, map_zero, mul_zero, add_zero, binomial_polynomial_linear]
  apply Finset.sum_congr rfl
  intro k _
  rw [Algebra.smul_def, Algebra.commutes]

omit [Algebra ℚ A] in
/-- Project each coefficient to a rational polynomial along an additive functional. -/
private def projectPolynomial (L : A →+ ℚ) (p : Polynomial A) : Polynomial ℚ :=
  ⟨⟨p.toFinsupp.coeff.mapRange L L.map_zero⟩⟩

omit [Algebra ℚ A] in
/-- Coefficient extraction after projection is just application of the functional. -/
private theorem coeff_projectPolynomial (L : A →+ ℚ) (p : Polynomial A) (j : ℕ) :
    (projectPolynomial L p).coeff j = L (p.coeff j) := rfl

omit [Algebra ℚ A] in
/-- Projection commutes with evaluation at natural exponents by additivity. -/
private theorem eval_projectPolynomial (L : A →+ ℚ) (p : Polynomial A) (n : ℕ) :
    (projectPolynomial L p).eval (n : ℚ) = L (p.eval (n : A)) := by
  rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 1),
    Polynomial.eval_eq_sum_range' (n := p.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [coeff_projectPolynomial, ← Nat.cast_pow, ← nsmul_eq_mul', map_nsmul]
  · apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [coeff_projectPolynomial, Polynomial.coeff_eq_zero_of_natDegree_lt hj]

/-- Natural-number evaluations distinguish polynomials over a rational associative algebra. -/
private theorem polynomial_eq_of_nat_eval (p q : Polynomial A)
    (h : ∀ n : ℕ, p.eval (n : A) = q.eval (n : A)) : p = q := by
  let b := Module.Free.chooseBasis ℚ A
  apply Polynomial.ext
  intro r
  apply b.repr.injective
  ext i
  let L : A →+ ℚ := (b.coord i).toAddMonoidHom
  have hpq : projectPolynomial L p = projectPolynomial L q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective
      (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℚ)))).mono
    rintro _ ⟨n, rfl⟩
    change (projectPolynomial L p).eval (n : ℚ) = (projectPolynomial L q).eval (n : ℚ)
    rw [eval_projectPolynomial, eval_projectPolynomial, h n]
  have hr := congrArg (fun P : Polynomial ℚ => P.coeff r) hpq
  simpa only [coeff_projectPolynomial, L, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply]
    using hr

omit [Algebra ℚ A] in
/-- Taylor translation by a natural number evaluates as addition of the two natural exponents. -/
private theorem taylor_eval_nat (p : Polynomial A) (q s : ℕ) :
    (p.taylor (q : A)).eval (s : A) = p.eval ((s + q : ℕ) : A) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, Polynomial.eval_add, hp, hr]
  | monomial n a =>
      simp only [Polynomial.taylor_monomial, Polynomial.eval_monomial]
      have he (p : Polynomial A) (k : ℕ) : (p ^ k).eval (s : A) = p.eval (s : A) ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, eval_mul_nat, ih, pow_succ]
      rw [eval_mul_nat, he, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]

/-- Translating the interpolating polynomial by a natural exponent corresponds to multiplying
by that power of the original series. -/
private theorem power_polynomial_taylor (f : PowerSeries A) (hf : f.constantCoeff = 1)
    (n q : ℕ) : (powerPolynomial f n).taylor (q : A) =
      ∑ p ∈ Finset.antidiagonal n,
        powerPolynomial f p.1 * Polynomial.C (PowerSeries.coeff p.2 (f ^ q)) := by
  apply polynomial_eq_of_nat_eval
  intro s
  rw [taylor_eval_nat, powerPolynomial_eval f hf, pow_add, PowerSeries.coeff_mul]
  simp only [Polynomial.eval_finsetSum, eval_mul_nat, Polynomial.eval_C,
    powerPolynomial_eval f hf]

/-- The derivative in the exponent variable multiplies by the formal logarithm. -/
private theorem power_polynomial_derivative (f : PowerSeries A) (hf : f.constantCoeff = 1)
    (n : ℕ) : (powerPolynomial f n).derivative = ∑ p ∈ Finset.antidiagonal n,
      Polynomial.C (PowerSeries.coeff p.1 (formalLog f)) * powerPolynomial f p.2 := by
  apply polynomial_eq_of_nat_eval
  intro q
  have h := congrArg (fun P : Polynomial A => P.coeff 1) (power_polynomial_taylor f hf n q)
  simpa only [Polynomial.taylor_coeff_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    Polynomial.eval_finsetSum, eval_mul_nat, Polynomial.eval_C,
    powerPolynomial_eval f hf, power_polynomial_linear] using h

/-- Coefficients in the exponent variable, assembled as a series in the original degree. -/
private def exponentCoefficient (f : PowerSeries A) (r : ℕ) : PowerSeries A :=
  PowerSeries.mk fun n => (powerPolynomial f n).coeff r

/-- The exponent-variable coefficient of order `r` is the `r`th logarithm power divided by `r!`. -/
private theorem exponent_coefficient_eq (f : PowerSeries A) (hf : f.constantCoeff = 1) (r : ℕ) :
    exponentCoefficient f r = (r.factorial : ℚ)⁻¹ • formalLog f ^ r := by
  have hfac : ∀ k : ℕ, (k.factorial : ℚ) • exponentCoefficient f k = formalLog f ^ k := by
    intro k
    induction k with
    | zero =>
        apply PowerSeries.ext
        intro n
        simpa only [Nat.factorial_zero, Nat.cast_one, one_smul, pow_zero,
          exponentCoefficient, PowerSeries.coeff_mk] using powerPolynomial_zero f hf n
    | succ k ih =>
        have hs : ((k + 1 : ℕ) : ℚ) • exponentCoefficient f (k + 1) =
            formalLog f * exponentCoefficient f k := by
          apply PowerSeries.ext
          intro n
          rw [PowerSeries.coeff_smul, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul']
          have h := congrArg (fun P : Polynomial A => P.coeff k)
            (power_polynomial_derivative f hf n)
          simpa only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul, PowerSeries.coeff_mul, exponentCoefficient,
            PowerSeries.coeff_mk, Nat.cast_succ] using h
        calc
          _ = (k.factorial : ℚ) • (((k + 1 : ℕ) : ℚ) • exponentCoefficient f (k + 1)) := by
            rw [Nat.factorial_succ, Nat.cast_mul, smul_smul, mul_comm]
          _ = formalLog f * ((k.factorial : ℚ) • exponentCoefficient f k) := by
            rw [hs, mul_smul_comm]
          _ = _ := by rw [ih, pow_succ']
  have hr : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [← hfac r, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- Exponentiating the formal logarithm recovers any series with unit constant coefficient. -/
theorem formal_exp_log (f : PowerSeries A) (hf : f.constantCoeff = 1) :
    formalExp (formalLog f) = f := by
  apply PowerSeries.ext
  intro n
  have hdegree : (powerPolynomial f n).natDegree ≤ n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    simp only [powerPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_map]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero, mul_zero]
    apply lt_of_le_of_lt _ (show k < r by omega)
    exact (Polynomial.natDegree_smul_le _ _).trans (descPochhammer_natDegree ℚ k).le
  have h := (powerPolynomial f n).eval_eq_sum_range' (Nat.lt_succ_of_le hdegree) (1 : A)
  rw [← Nat.cast_one, powerPolynomial_eval f hf, pow_one] at h
  rw [h]
  simp only [Nat.cast_one, one_pow, mul_one, formalExp, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [PowerSeries.coeff_smul, exponentCoefficient, PowerSeries.coeff_mk] using
    (congrArg (fun s : PowerSeries A => PowerSeries.coeff n s) (exponent_coefficient_eq f hf r)).symm

end Qatlib.Foundations.FormalLie.BchSeries
