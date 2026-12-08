/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Folded squares of second-kind Chebyshev polynomials

For the second-kind Chebyshev polynomial `Uₙ`, this module constructs the polynomial
`Nₙ` characterized by `Uₙ(t)^2 = Nₙ(t²)`. It proves the degree, leading coefficient,
and doubling relation for `Nₙ` over the rationals.
-/

@[expose] public section

namespace Qatlib.Concepts.PolynomialCalc.FoldedSquares

open Polynomial Polynomial.Chebyshev

/-- `↑(n + 1) = ↑n + 1`. -/
theorem nat_index_add_one (n : ℕ) : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
  simp [Nat.cast_add, Nat.cast_one]

/-- `↑(n + 2) = ↑n + 2`. -/
theorem nat_index_add_two (n : ℕ) : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by
  simp [Nat.cast_add, Nat.cast_ofNat]

/-- The numeral product `2 * X` is `C 2 * X`. -/
theorem two_mul_X : (2 * X : ℚ[X]) = C (2 : ℚ) * X := by
  have h2 : (2 : ℚ[X]) = C (2 : ℚ) := by
    rw [← Nat.cast_ofNat, ← C_eq_natCast]
    simp
  exact congrArg (fun p : ℚ[X] => p * X) h2

/-- Odd-versus-even coefficient vanishing for `Uₙ`. -/
theorem coeff_U_wrong_parity (n k : ℕ) (h : n % 2 ≠ k % 2) :
    (U ℚ (n : ℤ)).coeff k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    have hk : k ≠ 0 := by
      intro hk
      apply h
      simp [hk]
    rw [show ((0 : ℕ) : ℤ) = 0 by simp, U_zero]
    simp [coeff_one, hk]
  | one =>
    rw [Nat.cast_one, U_one, two_mul_X, coeff_C_mul, coeff_X]
    have hk : 1 ≠ k := by
      intro hk
      apply h
      simp [hk]
    simp [hk]
  | more n ih0 ih1 =>
    rw [nat_index_add_two, U_add_two, ← nat_index_add_one]
    rw [show ((2 * X) * U ℚ ((n + 1 : ℕ) : ℤ) : ℚ[X]) =
        C (2 : ℚ) * (X * U ℚ ((n + 1 : ℕ) : ℤ)) by
      rw [two_mul_X, mul_assoc]]
    simp only [coeff_sub, coeff_C_mul]
    cases k with
    | zero =>
      simp only [coeff_X_mul_zero, mul_zero, zero_sub, neg_eq_zero]
      exact ih0 0 (by omega)
    | succ j =>
      rw [coeff_X_mul]
      have h1 : (U ℚ ((n + 1 : ℕ) : ℤ)).coeff j = 0 := ih1 j (by omega)
      have h0 : (U ℚ n).coeff (j + 1) = 0 := ih0 (j + 1) (by omega)
      simp only [h1, h0, mul_zero, sub_self]

/-- A square of `Uₙ` has only even powers. -/
theorem coeff_U_sq_odd (n k : ℕ) (hk : k % 2 = 1) : ((U ℚ (n : ℤ)) ^ 2).coeff k = 0 := by
  rw [pow_two, coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro x hx
  have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  have hmod : (x.1 % 2 + x.2 % 2) % 2 = 1 := by
    rw [← Nat.add_mod, hsum, hk]
  have hparity : x.1 % 2 ≠ x.2 % 2 := by
    rcases Nat.mod_two_eq_zero_or_one x.1 with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one x.2 with h2 | h2
    · simp [h1, h2] at hmod
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2] at hmod
  by_cases hsame : n % 2 = x.1 % 2
  · have hzero : (U ℚ (n : ℤ)).coeff x.2 = 0 :=
      coeff_U_wrong_parity n x.2 (by
        intro h
        exact hparity (h.symm.trans hsame).symm)
    simp [hzero]
  · have hzero : (U ℚ (n : ℤ)).coeff x.1 = 0 :=
      coeff_U_wrong_parity n x.1 hsame
    simp [hzero]

/-- Coefficient of `p(X ^ 2)`: even degrees read `p`, odd degrees vanish. -/
theorem coeff_comp_X_sq (p : ℚ[X]) (k : ℕ) :
    (p.comp (X ^ 2)).coeff k = if Even k then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq]
    by_cases hk : Even k <;> simp [hk]
  | monomial m a =>
    rw [monomial_comp]
    have hpow : ((X : ℚ[X]) ^ 2) ^ m = X ^ (2 * m) := by
      rw [← pow_mul, mul_comm]
    rw [hpow, coeff_C_mul_X_pow, coeff_monomial]
    by_cases hk : Even k
    · obtain ⟨r, rfl⟩ := hk
      have hdiv : (r + r) / 2 = r := by omega
      have htwo : r + r = 2 * r := by ring
      by_cases hrm : r = m
      · subst hrm
        simp [htwo]
      · have hne : r + r ≠ 2 * m := by
          intro hsum
          apply hrm
          exact Nat.mul_left_cancel (by decide : 0 < 2) (htwo.symm.trans hsum)
        have he : Even (r + r) := ⟨r, rfl⟩
        have hmne : m ≠ r := fun h => hrm h.symm
        rw [ite_eq_right hne]
        simp [he, hdiv, hmne]
    · have hkne : k ≠ 2 * m := by
        intro hkm
        exact hk (by rw [hkm]; exact even_two_mul m)
      rw [ite_eq_right hkne, ite_eq_right hk]

/-- The polynomial `Nₙ` satisfying `Uₙ(t) ^ 2 = Nₙ(t ^ 2)`. -/
noncomputable def cosineSquare (n : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (n + 1), monomial i ((U ℚ (n : ℤ) ^ 2).coeff (2 * i))

/-- Read one coefficient of the folded square. -/
theorem coeff_cosineSquare (n i : ℕ) :
    (cosineSquare n).coeff i =
      if i < n + 1 then ((U ℚ (n : ℤ)) ^ 2).coeff (2 * i) else 0 := by
  classical
  unfold cosineSquare
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

/-- Folding is inverted by substituting `X ^ 2`. -/
theorem cosineSquare_comp_sq (n : ℕ) :
    (cosineSquare n).comp (X ^ 2) = (U ℚ (n : ℤ)) ^ 2 := by
  ext k
  rw [coeff_comp_X_sq]
  by_cases hk : Even k
  · obtain ⟨r, rfl⟩ := hk
    have hdiv : (r + r) / 2 = r := by omega
    have he : Even (r + r) := ⟨r, rfl⟩
    rw [coeff_cosineSquare]
    simp only [he, hdiv]
    by_cases hr : r < n + 1
    · have htwo : 2 * r = r + r := by omega
      simp [hr, htwo]
    · have hdeg : ((U ℚ (n : ℤ)) ^ 2).natDegree = 2 * n := by
        have hlead : (U ℚ (n : ℤ)).leadingCoeff * (U ℚ (n : ℤ)).leadingCoeff ≠ 0 := by
          simp only [leadingCoeff_U_natCast]
          positivity
        rw [pow_two, natDegree_mul' hlead, natDegree_U_natCast]
        omega
      have hlt : ((U ℚ (n : ℤ)) ^ 2).natDegree < r + r := by
        rw [hdeg]
        omega
      simp [hr, coeff_eq_zero_of_natDegree_lt hlt]
  · have hmod : k % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · exact False.elim (hk ⟨k / 2, by
          have := Nat.mod_add_div k 2
          simp only [h0, zero_add] at this
          omega⟩)
      · exact h1
    simp only [hk]
    exact (coeff_U_sq_odd n k hmod).symm

/-- `(2 ^ n) ^ 2 = 4 ^ n`. -/
theorem two_pow_sq (n : ℕ) : ((2 : ℚ) ^ n) ^ 2 = 4 ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- `Nₙ` has degree `n`. -/
theorem natDegree_cosineSquare (n : ℕ) : (cosineSquare n).natDegree = n := by
  have hle : (cosineSquare n).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_cosineSquare]
    simp [show ¬ i < n + 1 by omega]
  have hcoeff : (cosineSquare n).coeff n = (4 : ℚ) ^ n := by
    rw [coeff_cosineSquare]
    simp only [lt_add_one, ite_true]
    have hdeg : ((U ℚ (n : ℤ)) ^ 2).natDegree = 2 * n := by
      have hlead : (U ℚ (n : ℤ)).leadingCoeff * (U ℚ (n : ℤ)).leadingCoeff ≠ 0 := by
        simp only [leadingCoeff_U_natCast]
        positivity
      rw [pow_two, natDegree_mul' hlead, natDegree_U_natCast]
      omega
    rw [show 2 * n = ((U ℚ (n : ℤ)) ^ 2).natDegree by rw [hdeg], ← leadingCoeff,
      leadingCoeff_pow, leadingCoeff_U_natCast, two_pow_sq]
  have hne : (cosineSquare n).coeff n ≠ 0 := by
    rw [hcoeff]
    positivity
  exact Nat.le_antisymm hle (le_natDegree_of_ne_zero hne)

/-- Leading coefficient of the folded square. -/
theorem leadingCoeff_cosineSquare (n : ℕ) : (cosineSquare n).leadingCoeff = (4 : ℚ) ^ n := by
  rw [leadingCoeff, natDegree_cosineSquare, coeff_cosineSquare]
  simp only [lt_add_one, ite_true]
  have hdeg : ((U ℚ (n : ℤ)) ^ 2).natDegree = 2 * n := by
    have hlead0 : (U ℚ (n : ℤ)).leadingCoeff * (U ℚ (n : ℤ)).leadingCoeff ≠ 0 := by
      simp only [leadingCoeff_U_natCast]
      positivity
    rw [pow_two, natDegree_mul' hlead0, natDegree_U_natCast]
    omega
  rw [show 2 * n = ((U ℚ (n : ℤ)) ^ 2).natDegree by rw [hdeg], ← leadingCoeff,
    leadingCoeff_pow, leadingCoeff_U_natCast, two_pow_sq]

/-- Substitution of `X ^ 2` is injective. -/
theorem comp_X_sq_injective {p q : ℚ[X]} (h : p.comp (X ^ 2) = q.comp (X ^ 2)) : p = q := by
  ext i
  have hc := congrArg (fun r : ℚ[X] => r.coeff (2 * i)) h
  rw [coeff_comp_X_sq, coeff_comp_X_sq] at hc
  have he : Even (2 * i) := even_two_mul i
  have hdiv : 2 * i / 2 = i := by omega
  simp only [he, hdiv] at hc
  exact hc

/-- Adjacent Chebyshev values satisfy `Uₙ₊₁² - 2t Uₙ₊₁ Uₙ + Uₙ² = 1`. -/
theorem U_adjacent_square (n : ℕ) :
    (U ℚ ((n : ℤ) + 1)) ^ 2 - 2 * X * U ℚ ((n : ℤ) + 1) * U ℚ (n : ℤ) +
      (U ℚ (n : ℤ)) ^ 2 = 1 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, U_zero, show ((0 : ℤ) + 1) = 1 by omega, U_one]
    ring
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [hn]
    have hU := U_add_two ℚ (n : ℤ)
    rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, hU]
    generalize a : U ℚ ((n : ℤ) + 1) = u at ih ⊢
    generalize b : U ℚ (n : ℤ) = v at ih ⊢
    linear_combination ih

/-- The Chebyshev Pythagorean identity `Tₙ₊₁² + (1 - t²) Uₙ² = 1`. -/
theorem chebyshev_pythag (n : ℕ) :
    (T ℚ ((n : ℤ) + 1)) ^ 2 + (1 - X ^ 2) * (U ℚ (n : ℤ)) ^ 2 = 1 := by
  have h := T_eq_U_sub_X_mul_U ℚ ((n : ℤ) + 1)
  have : (n : ℤ) + 1 - 1 = (n : ℤ) := by omega
  rw [this] at h
  have hadj := U_adjacent_square n
  rw [h]
  generalize a : U ℚ ((n : ℤ) + 1) = u at hadj ⊢
  generalize b : U ℚ (n : ℤ) = v at hadj ⊢
  linear_combination hadj

/-- The linear bridge `t Tₙ₊₁ - Tₙ = (t² - 1) Uₙ`. -/
theorem cross_rel (n : ℕ) :
    X * T ℚ ((n : ℤ) + 1) - T ℚ (n : ℤ) = (X ^ 2 - 1) * U ℚ (n : ℤ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, T_zero, show ((0 : ℤ) + 1) = 1 by omega, T_one, U_zero]
    ring
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [hn]
    have hT := T_add_two ℚ (n : ℤ)
    have hjoin : U ℚ ((n : ℤ) + 1) = T ℚ ((n : ℤ) + 1) + X * U ℚ (n : ℤ) := by
      have h := T_eq_U_sub_X_mul_U ℚ ((n : ℤ) + 1)
      have : (n : ℤ) + 1 - 1 = (n : ℤ) := by omega
      rw [this] at h
      rw [h]
      ring
    calc
      X * T ℚ ((n : ℤ) + 2) - T ℚ ((n : ℤ) + 1)
          = X * (2 * X * T ℚ ((n : ℤ) + 1) - T ℚ (n : ℤ)) - T ℚ ((n : ℤ) + 1) := by rw [hT]
      _ = (X ^ 2 - 1) * T ℚ ((n : ℤ) + 1) + X * (X * T ℚ ((n : ℤ) + 1) - T ℚ (n : ℤ)) := by
        ring
      _ = (X ^ 2 - 1) * T ℚ ((n : ℤ) + 1) + X * ((X ^ 2 - 1) * U ℚ (n : ℤ)) := by rw [ih]
      _ = (X ^ 2 - 1) * (T ℚ ((n : ℤ) + 1) + X * U ℚ (n : ℤ)) := by ring
      _ = (X ^ 2 - 1) * U ℚ ((n : ℤ) + 1) := by rw [hjoin]

/-- Cassini identity `Tₙ Uₙ₊₁ - Tₙ₊₁ Uₙ = t`. -/
theorem chebyshev_casini (n : ℕ) :
    T ℚ (n : ℤ) * U ℚ ((n : ℤ) + 1) - T ℚ ((n : ℤ) + 1) * U ℚ (n : ℤ) = X := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, T_zero, U_zero, show ((0 : ℤ) + 1) = 1 by omega, T_one, U_one]
    ring
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [hn]
    have hT := T_add_two ℚ (n : ℤ)
    have hU := U_add_two ℚ (n : ℤ)
    calc
      T ℚ ((n : ℤ) + 1) * U ℚ ((n : ℤ) + 2) - T ℚ ((n : ℤ) + 2) * U ℚ ((n : ℤ) + 1)
          = T ℚ ((n : ℤ) + 1) * (2 * X * U ℚ ((n : ℤ) + 1) - U ℚ (n : ℤ))
            - (2 * X * T ℚ ((n : ℤ) + 1) - T ℚ (n : ℤ)) * U ℚ ((n : ℤ) + 1) := by
          rw [hT, hU]
      _ = T ℚ (n : ℤ) * U ℚ ((n : ℤ) + 1) - T ℚ ((n : ℤ) + 1) * U ℚ (n : ℤ) := by ring
      _ = X := ih

/-- Even and odd length-doubling formulas for `U`. -/
theorem U_double_aux (n : ℕ) :
    U ℚ (2 * (n : ℤ)) = 2 * T ℚ (n : ℤ) * U ℚ (n : ℤ) - 1 ∧
      U ℚ (2 * (n : ℤ) + 1) = 2 * T ℚ ((n : ℤ) + 1) * U ℚ (n : ℤ) := by
  induction n with
  | zero =>
    constructor
    · simp only [Nat.cast_zero, U_zero, T_zero]
      norm_num
    · rw [Nat.cast_zero]
      rw [show (2 * (0 : ℤ) + 1) = 1 by ring]
      rw [show ((0 : ℤ) + 1) = 1 by omega]
      rw [U_one, T_one, U_zero]
      ring
  | succ n ih =>
    rcases ih with ⟨ihEven, ihOdd⟩
    have hn : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    have hrecE := U_add_two ℚ (2 * (n : ℤ))
    have hrecO := U_add_two ℚ (2 * (n : ℤ) + 1)
    have hjoin : U ℚ ((n : ℤ) + 1) = T ℚ ((n : ℤ) + 1) + X * U ℚ (n : ℤ) := by
      have h := T_eq_U_sub_X_mul_U ℚ ((n : ℤ) + 1)
      have : (n : ℤ) + 1 - 1 = (n : ℤ) := by omega
      rw [this] at h
      rw [h]
      ring
    have hT2 := T_add_two ℚ (n : ℤ)
    have hcross := cross_rel n
    have hpy := chebyshev_pythag n
    have hcas := chebyshev_casini n
    have hEven : U ℚ (2 * ((n + 1 : ℕ) : ℤ)) =
        2 * T ℚ ((n : ℤ) + 1) * U ℚ ((n : ℤ) + 1) - 1 := by
      rw [hn, show 2 * ((n : ℤ) + 1) = 2 * (n : ℤ) + 2 by ring, hrecE, ihOdd, ihEven, hjoin]
      linear_combination (norm := ring) -2 * hpy + (2 * U ℚ (n : ℤ)) * hcross
    have hOdd : U ℚ (2 * ((n + 1 : ℕ) : ℤ) + 1) =
        2 * T ℚ (((n + 1 : ℕ) : ℤ) + 1) * U ℚ ((n + 1 : ℕ) : ℤ) := by
      rw [hn]
      rw [show 2 * ((n : ℤ) + 1) + 1 = 2 * (n : ℤ) + 1 + 2 by ring, hrecO]
      rw [show (2 * (n : ℤ) + 1 + 1) = 2 * ((n + 1 : ℕ) : ℤ) by rw [hn]; ring, hEven]
      rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, hT2, ihOdd, hjoin]
      have hcas' : T ℚ (n : ℤ) * (T ℚ ((n : ℤ) + 1) + X * U ℚ (n : ℤ)) -
          T ℚ ((n : ℤ) + 1) * U ℚ (n : ℤ) = X := by
        rw [← hjoin]
        exact hcas
      linear_combination (norm := ring) 2 * hcas'
    exact ⟨hEven, hOdd⟩

/-- Odd doubling `U_{2n+1} = 2 Tₙ₊₁ Uₙ`. -/
theorem U_odd_double (n : ℕ) :
    U ℚ (2 * (n : ℤ) + 1) = 2 * T ℚ ((n : ℤ) + 1) * U ℚ (n : ℤ) :=
  (U_double_aux n).2

/-- The algebraic length-doubling square identity in the cosine variable. -/
theorem U_double_square (n : ℕ) :
    (U ℚ (2 * (n : ℤ) + 1)) ^ 2 - 4 * (U ℚ (n : ℤ)) ^ 2 =
      -4 * (1 - X ^ 2) * (U ℚ (n : ℤ)) ^ 4 := by
  rw [U_odd_double]
  linear_combination (norm := ring) (4 * (U ℚ (n : ℤ)) ^ 2) * chebyshev_pythag n

/-- Folded form of the doubling square identity. -/
theorem cosineSquare_double (n : ℕ) :
    cosineSquare (2 * n + 1) - 4 * cosineSquare n =
      -4 * (1 - X) * (cosineSquare n) ^ 2 := by
  apply comp_X_sq_injective
  simp only [sub_comp, mul_comp, pow_comp, cosineSquare_comp_sq, one_comp, X_comp]
  have hconst : ((4 : ℚ[X])).comp (X ^ 2) = 4 := by simp
  have hneg : ((-4 : ℚ[X])).comp (X ^ 2) = -4 := by simp
  rw [hconst, hneg]
  have hpow : ((U ℚ (n : ℤ)) ^ 2) ^ 2 = (U ℚ (n : ℤ)) ^ 4 := by
    rw [← pow_mul]
  rw [hpow]
  have hidx : ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hidx]
  exact U_double_square n

end Qatlib.Concepts.PolynomialCalc.FoldedSquares
