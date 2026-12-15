/-
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiyuan Tan, Qatlib Contributors
Adapted from https://github.com/Jiyuan-Tan/CausalSmith@e298f64
-/

module

public import Qatlib.Foundations.Operator.Functions.CbmdAnalysis.Approximation.Causalean.Mathlib.Analysis.Approximation.Chebyshev.Kernel

@[expose] public section

/-!
# Trigonometric extraction and coefficient bounds

This module relates even trigonometric polynomials to algebraic polynomials evaluated at cosine.
It defines the coefficient ℓ¹ quantity `polyCoeffL1` and bounds it for Chebyshev polynomials and
finite cosine sums, providing coefficient control for the approximation constructions supporting
[WangEtAl2026].

## Main statements

* `even_trigPoly_exists_polynomial`: an even trigonometric polynomial is a polynomial in cosine
  with the same degree bound.
* `chebyshev_coeffL1_le`: the coefficient ℓ¹ quantity of the degree-`n` Chebyshev polynomial is
  at most `3 ^ n`.
* `cosine_sum_exists_polynomial`: finite cosine sums have polynomial representations with
  explicit coefficient bounds.

## References

* [Wang et al., 2026][WangEtAl2026]
-/

namespace Qatlib.Foundations.CbmdAnalysis.Approximation

section

namespace Causalean.Mathlib.Analysis.JacksonApproximation

open Real Polynomial
open scoped BigOperators
open scoped BigOperators

/-- An abbreviation for the predicate that a real function is a trigonometric polynomial with
frequencies at most the given degree. -/
abbrev IsTrigPolyLE :=
  Causalean.Mathlib.Analysis.BernsteinSzegoTrig.IsTrigPolyLE

/-- The sum of the absolute values of the coefficients of a real polynomial. -/
noncomputable def polyCoeffL1 (p : Polynomial ℝ) : ℝ :=
  ∑ n ∈ p.support, |p.coeff n|

/-- The coefficient ℓ¹ quantity can be computed by summing over any initial range strictly
exceeding the natural degree. -/
private lemma polyCoeffL1_eq_sum_range_of_natDegree_lt (p : Polynomial ℝ) {m : ℕ}
    (hp : p.natDegree < m) :
    polyCoeffL1 p = ∑ k ∈ Finset.range m, |p.coeff k| := by
  change p.sum (fun _ c => |c|) = _
  exact p.sum_over_range' (fun _ => abs_zero) m hp

/-- The zero polynomial has coefficient ℓ¹ quantity zero. -/
private lemma polyCoeffL1_zero : polyCoeffL1 (0 : Polynomial ℝ) = 0 := by
  simp [polyCoeffL1]

/-- The coefficient ℓ¹ quantity is subadditive under polynomial addition. -/
private lemma polyCoeffL1_add_le (p q : Polynomial ℝ) :
    polyCoeffL1 (p + q) ≤ polyCoeffL1 p + polyCoeffL1 q := by

  let m := max p.natDegree q.natDegree + 1
  rw [polyCoeffL1_eq_sum_range_of_natDegree_lt (p + q)
      (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (Nat.lt_succ_self _)),
    polyCoeffL1_eq_sum_range_of_natDegree_lt p
      (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)),
    polyCoeffL1_eq_sum_range_of_natDegree_lt q
      (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [Polynomial.coeff_add] using abs_add_le (p.coeff i) (q.coeff i)

/-- The coefficient ℓ¹ quantity of a difference is bounded by the sum of the two coefficient ℓ¹
quantities. -/
private lemma polyCoeffL1_sub_le (p q : Polynomial ℝ) :
    polyCoeffL1 (p - q) ≤ polyCoeffL1 p + polyCoeffL1 q := by
  let m := max p.natDegree q.natDegree + 1
  rw [polyCoeffL1_eq_sum_range_of_natDegree_lt (p - q)
      (lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (Nat.lt_succ_self _)),
    polyCoeffL1_eq_sum_range_of_natDegree_lt p
      (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)),
    polyCoeffL1_eq_sum_range_of_natDegree_lt q
      (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [sub_eq_add_neg, Polynomial.coeff_add, Polynomial.coeff_neg, abs_neg] using
      abs_add_le (p.coeff i) (-q.coeff i)

/-- Scalar multiplication scales the coefficient ℓ¹ quantity by the absolute value of the
scalar. -/
private lemma polyCoeffL1_smul (c : ℝ) (p : Polynomial ℝ) :
    polyCoeffL1 (c • p) = |c| * polyCoeffL1 p := by
  rw [polyCoeffL1_eq_sum_range_of_natDegree_lt (c • p)
      (lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _) (Nat.lt_succ_self _)),
    polyCoeffL1_eq_sum_range_of_natDegree_lt p (Nat.lt_succ_self _)]
  simp only [Polynomial.coeff_smul, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Multiplication by the polynomial variable preserves the coefficient ℓ¹ quantity. -/
private lemma polyCoeffL1_X_mul (p : Polynomial ℝ) :
    polyCoeffL1 (Polynomial.X * p) = polyCoeffL1 p := by
  by_cases hp : p = 0
  · simp [hp, polyCoeffL1]
  · rw [polyCoeffL1_eq_sum_range_of_natDegree_lt (Polynomial.X * p)
        (m := p.natDegree + 2) (by rw [Polynomial.natDegree_X_mul hp]; omega),
      polyCoeffL1_eq_sum_range_of_natDegree_lt p (Nat.lt_succ_self _)]

    rw [show p.natDegree + 2 = (p.natDegree + 1) + 1 by omega,
      Finset.sum_range_succ']
    simp only [Polynomial.coeff_X_mul_zero, abs_zero, add_zero, Nat.succ_eq_add_one,
      Polynomial.coeff_X_mul]

/-- The coefficient ℓ¹ quantity of a finite sum is bounded by the sum of the individual
coefficient ℓ¹ quantities. -/
private lemma polyCoeffL1_sum_le {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyCoeffL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyCoeffL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyCoeffL1_zero]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (polyCoeffL1_add_le _ _).trans (add_le_add_right ih _)

/-- Every even trigonometric polynomial of degree at most `n` is a polynomial in cosine of
natural degree at most `n`. -/
theorem even_trigPoly_exists_polynomial {n : ℕ} {q : ℝ → ℝ}
    (hq : IsTrigPolyLE n q) (heven : Function.Even q) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t : ℝ, p.eval (Real.cos t) = q t := by
  classical
  rcases hq with ⟨a, b, hq⟩
  let p : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (a k) * Polynomial.Chebyshev.T ℝ (k : ℤ)
  refine ⟨p, ?_, ?_⟩
  · dsimp [p]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · intro t
    have ht := hq t
    have hnt := hq (-t)
    rw [heven t] at hnt
    simp only [mul_neg, Real.cos_neg, Real.sin_neg] at hnt
    have hnt' : q t = ∑ k ∈ Finset.range (n + 1),
        (a k * Real.cos ((k : ℝ) * t) - b k * Real.sin ((k : ℝ) * t)) := by
      simpa [sub_eq_add_neg] using hnt

    have hcos : q t = ∑ k ∈ Finset.range (n + 1),
        a k * Real.cos ((k : ℝ) * t) := by
      calc
        q t = (q t + q t) / 2 := by ring
        _ = ((∑ k ∈ Finset.range (n + 1),
                (a k * Real.cos ((k : ℝ) * t) + b k * Real.sin ((k : ℝ) * t))) +
              (∑ k ∈ Finset.range (n + 1),
                (a k * Real.cos ((k : ℝ) * t) - b k * Real.sin ((k : ℝ) * t)))) / 2 := by
              rw [← ht, ← hnt']
        _ = ∑ k ∈ Finset.range (n + 1), a k * Real.cos ((k : ℝ) * t) := by
              rw [← Finset.sum_add_distrib, Finset.sum_div]
              apply Finset.sum_congr rfl
              intro k _
              ring
    rw [hcos]
    dsimp [p]
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_C_mul, Polynomial.Chebyshev.T_real_cos]
    norm_num

/-- A real polynomial of natural degree at most `n`, composed with cosine, is an even
trigonometric polynomial of degree at most `n`. -/
theorem polynomial_cos_is_even_trigPoly {n : ℕ} (p : Polynomial ℝ)
    (hp : p.natDegree ≤ n) :
    IsTrigPolyLE n (fun t => p.eval (Real.cos t)) ∧
      Function.Even (fun t => p.eval (Real.cos t)) := by
  refine ⟨Causalean.Mathlib.Analysis.BernsteinSzegoTrig.cosComp_isTrigPolyLE p n hp, ?_⟩
  intro t
  simp

/-- The coefficient ℓ¹ quantity of the degree-`n` Chebyshev polynomial of the first kind is at
most `3 ^ n`. -/
theorem chebyshev_coeffL1_le (n : ℕ) :
    polyCoeffL1 (Polynomial.Chebyshev.T ℝ (n : ℤ)) ≤ (3 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
      change polyCoeffL1 (Polynomial.Chebyshev.T ℝ 0) ≤ 1
      rw [Polynomial.Chebyshev.T_zero,
        polyCoeffL1_eq_sum_range_of_natDegree_lt (1 : Polynomial ℝ) (m := 1) (by simp)]
      simp
  | one =>
      norm_num only [Nat.cast_one, pow_one]
      rw [Polynomial.Chebyshev.T_one,
        polyCoeffL1_eq_sum_range_of_natDegree_lt Polynomial.X (m := 2) (by simp)]
      norm_num [Finset.sum_range_succ, Polynomial.coeff_X]
  | more n hn hn1 =>
      have hT :
          Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
            (2 : ℝ) • (Polynomial.X *
              Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)) -
              Polynomial.Chebyshev.T ℝ (n : ℤ) := by
        convert! Polynomial.Chebyshev.T_add_two ℝ (n : ℤ) using 1
        simp only [Nat.cast_add, Nat.cast_one,
            Polynomial.smul_eq_C_mul, Polynomial.C_ofNat, mul_assoc]
      rw [hT]
      calc
        polyCoeffL1 ((2 : ℝ) • (Polynomial.X *
              Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)) -
              Polynomial.Chebyshev.T ℝ (n : ℤ))
            ≤ polyCoeffL1 ((2 : ℝ) • (Polynomial.X *
                Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ))) +
                polyCoeffL1 (Polynomial.Chebyshev.T ℝ (n : ℤ)) :=
              polyCoeffL1_sub_le _ _
        _ = 2 * polyCoeffL1 (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)) +
                polyCoeffL1 (Polynomial.Chebyshev.T ℝ (n : ℤ)) := by
              rw [polyCoeffL1_smul, polyCoeffL1_X_mul]
              norm_num
        _ ≤ 2 * (3 : ℝ) ^ (n + 1) + (3 : ℝ) ^ n := by gcongr
        _ = 7 * (3 : ℝ) ^ n := by
              rw [pow_succ]
              ring
        _ ≤ 9 * (3 : ℝ) ^ n := by
              gcongr
              norm_num
        _ = (3 : ℝ) ^ (n + 2) := by
              rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, pow_succ]
              ring

/-- A cosine sum through frequency `n` is represented by a polynomial of degree at most `n`,
whose coefficient ℓ¹ quantity is at most the sum of `|a k| * 3 ^ k`. -/
theorem cosine_sum_exists_polynomial (n : ℕ) (a : ℕ → ℝ) :
    ∃ p : Polynomial ℝ,
      p.natDegree ≤ n ∧
      (∀ t : ℝ,
        p.eval (Real.cos t) = ∑ k ∈ Finset.range (n + 1), a k * Real.cos ((k : ℝ) * t)) ∧
      polyCoeffL1 p ≤ ∑ k ∈ Finset.range (n + 1), |a k| * (3 : ℝ) ^ k := by
  classical
  let p : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (a k) * Polynomial.Chebyshev.T ℝ (k : ℤ)
  refine ⟨p, ?_, ?_, ?_⟩
  · dsimp [p]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · intro t
    dsimp [p]
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_C_mul, Polynomial.Chebyshev.T_real_cos]
    norm_num
  · dsimp [p]
    calc
      polyCoeffL1 (∑ k ∈ Finset.range (n + 1),
          Polynomial.C (a k) * Polynomial.Chebyshev.T ℝ (k : ℤ))
          ≤ ∑ k ∈ Finset.range (n + 1),
              polyCoeffL1 (Polynomial.C (a k) *
                Polynomial.Chebyshev.T ℝ (k : ℤ)) := polyCoeffL1_sum_le _ _
      _ = ∑ k ∈ Finset.range (n + 1),
              |a k| * polyCoeffL1 (Polynomial.Chebyshev.T ℝ (k : ℤ)) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Polynomial.C_mul', polyCoeffL1_smul]
      _ ≤ ∑ k ∈ Finset.range (n + 1), |a k| * (3 : ℝ) ^ k := by
            exact Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (chebyshev_coeffL1_le k) (abs_nonneg (a k))

end Causalean.Mathlib.Analysis.JacksonApproximation

end
end Qatlib.Foundations.CbmdAnalysis.Approximation
