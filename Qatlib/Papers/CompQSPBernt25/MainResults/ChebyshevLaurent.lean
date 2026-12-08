/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-!
# The Chebyshev response in real QSP

[Berntson and Sünderhauf, arXiv:2406.04246v2](https://arxiv.org/pdf/2406.04246v2),
Appendix A.2, equations (A.12) and (A.13).
The symmetric Laurent lift of a Chebyshev expansion has the polynomial's parity.
The ordinary polynomial below encodes this lift by clearing its negative powers
and taking the square of the spectral variable as the input.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Polynomial
open scoped BigOperators

namespace Qatlib.Papers.CompQSPBernt25.MainResults

/-- The first-kind Chebyshev polynomial evaluated at the real coordinate of a
unit-circle point is the average of the two opposite Laurent powers. -/
theorem chebyshev_eval_unit_circle (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    Complex.ofReal ((Chebyshev.T ℝ (n : ℤ)).eval z.re) = (z ^ n + (z⁻¹) ^ n) / 2 := by
  have hzn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have hx : Real.cos z.arg = z.re := by simp [Complex.cos_arg hzn, hz]
  rw [← hx, Chebyshev.T_real_cos, Complex.ofReal_cos]
  simp only [Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.cos]
  have hmul : (n : ℂ) * ((z.arg : ℂ) * Complex.I) =
      (n * (z.arg : ℂ)) * Complex.I := by ring
  rw [← hmul, Complex.exp_nat_mul, hexp, neg_mul, Complex.exp_neg, ← hmul,
    Complex.exp_nat_mul, hexp, inv_pow]

/-- A degree-`d` polynomial of parity `d` has a Chebyshev expansion supported
on indices at most `d` and of that same parity. -/
theorem exists_chebyshev_parity_expansion (p : ℝ[X]) (d : ℕ)
    (hdeg : p.natDegree ≤ d)
    (hpar : ∀ x : ℝ, p.eval (-x) = (-1 : ℝ)^d * p.eval x) :
    ∃ c : ℕ → ℝ, (∀ n, n % 2 ≠ d % 2 → c n = 0) ∧
      ∀ x : ℝ, p.eval x = ∑ n ∈ Finset.range (d + 1), c n * (Chebyshev.T ℝ (n : ℤ)).eval x := by
  let S := Chebyshev.chebyshevTSequence (R := ℝ)
  have hunit (i : ℕ) (_hi : i ≤ d) : IsUnit (S i).leadingCoeff := by
    apply isUnit_iff_ne_zero.mpr
    exact leadingCoeff_ne_zero.mpr (S.ne_zero i)
  have spanP : p ∈ Submodule.span ℝ (S '' Set.Iic d) := by
    rw [S.span_degreeLE hunit]
    exact mem_degreeLE.mpr (p.degree_le_natDegree.trans (by exact_mod_cast hdeg))
  have hset : (↑(Finset.range (d + 1)) : Set ℕ) = Set.Iic d := by ext n; simp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun'
    (R := ℝ) (v := S) (s := Finset.range (d + 1))).mp (by rw [hset]; exact spanP)
  have hev (x : ℝ) : p.eval x =
      ∑ n ∈ Finset.range (d + 1), a n * (Chebyshev.T ℝ (n : ℤ)).eval x := by
    rw [← ha, Polynomial.eval_finsetSum]
    simp [S, Chebyshev.chebyshevTSequence, Polynomial.eval_smul]
  refine ⟨fun n => if n % 2 = d % 2 then a n else 0, ?_, fun x => ?_⟩
  · intro n hn
    simp [hn]
  have hsym : p.eval x = (p.eval x + (-1 : ℝ)^d * p.eval (-x)) / 2 := by
    rw [hpar x, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    p.eval x = (p.eval x + (-1 : ℝ)^d * p.eval (-x)) / 2 := hsym
    _ = ∑ n ∈ Finset.range (d + 1),
        (((if n % 2 = d % 2 then a n else 0) : ℝ) * (Chebyshev.T ℝ (n : ℤ)).eval x) := by
      rw [hev x, hev (-x), Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Chebyshev.T_eval_neg, Int.cast_negOnePow_natCast]
      have sign (m : ℕ) : (-1 : ℝ)^m = (-1 : ℝ)^(m % 2) := by
        nth_rw 1 [← Nat.mod_add_div m 2]
        rw [pow_add, pow_mul]
        norm_num
      rw [sign n, sign d]
      have hn' : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hd' : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hn' with hn' | hn' <;> rcases hd' with hd' | hd' <;>
        rw [hn', hd'] <;> norm_num <;> ring

/-- The symmetric Laurent lift of Chebyshev coefficients, encoded as an
ordinary polynomial with (F(z) = z^{-d} P(z^2)). -/
def chebyshevSignalPolynomial (c : ℕ → ℝ) (d : ℕ) : ℂ[X] :=
  ∑ n ∈ Finset.range (d + 1),
    C ((c n / 2 : ℝ) : ℂ) * (X^((d + n) / 2) + X^((d - n) / 2))

/-- The Chebyshev signal polynomial has real coefficients and degree at most
the chosen Laurent degree. -/
theorem chebyshev_signal_polynomial_properties (c : ℕ → ℝ) (d : ℕ) :
    (chebyshevSignalPolynomial c d).map (starRingEnd ℂ) = chebyshevSignalPolynomial c d ∧
      (chebyshevSignalPolynomial c d).natDegree ≤ d := by
  constructor
  · unfold chebyshevSignalPolynomial
    rw [Polynomial.map_sum]
    simp [map_ofNat]
  · unfold chebyshevSignalPolynomial
    apply natDegree_sum_le_of_forall_le
    intro n hn
    exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le
      ((natDegree_X_pow_le _).trans (by have := Finset.mem_range.mp hn; omega))
      ((natDegree_X_pow_le _).trans (by omega))))

/-- Evaluating the encoded symmetric Laurent lift on the unit circle recovers
the input real polynomial after the spectral change of variables. -/
theorem chebyshev_signal_polynomial_eval (p : ℝ[X]) (d : ℕ) (c : ℕ → ℝ)
    (hpar : ∀ n, n % 2 ≠ d % 2 → c n = 0)
    (hc : ∀ x : ℝ, p.eval x = ∑ n ∈ Finset.range (d + 1),
      c n * (Chebyshev.T ℝ (n : ℤ)).eval x) {z : ℂ} (hz : ‖z‖ = 1) :
    (chebyshevSignalPolynomial c d).eval (z^2) = z^d * Complex.ofReal (p.eval z.re) := by
  rw [hc z.re, chebyshevSignalPolynomial, Polynomial.eval_finsetSum]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hnd : n % 2 = d % 2
  · have ht : n ≤ d := by have := Finset.mem_range.mp hn; omega
    have hp : 2 * ((d + n) / 2) = d + n := by omega
    have hm : 2 * ((d - n) / 2) = d - n := by omega
    have hzn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have hi : z ^ d * (z⁻¹) ^ n = z ^ (d - n) := by
      calc
        _ = z ^ (d - n + n) * (z⁻¹) ^ n := by rw [Nat.sub_add_cancel ht]
        _ = _ := by
          rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hzn, one_pow, mul_one]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_mul, chebyshev_eval_unit_circle n z hz]
    rw [← pow_mul, ← pow_mul, hp, hm, pow_add, ← hi]
    ring
  · simp [hpar n hnd]

end Qatlib.Papers.CompQSPBernt25.MainResults
