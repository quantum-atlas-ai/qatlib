/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.IntegerFactor21.MainResults.Notation.SourceCost
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Lemma 2.4 — recovering the factors from `a q + b p`

Source: Harvey--Hittmeir, fixed arXiv:2105.11105v1, Lemma 2.4, p. 3
(<https://arxiv.org/abs/2105.11105v1>).

The paper tests an integer candidate `u` for the form `a q + b p` and
recovers the semiprime factors upon success. This module formalizes the
root identities over the integers and the conditional recovery step over
the naturals, for a candidate already known to have that form.

* `root_aq`, `root_bp`: `a q` and `b p` are roots of `Y² − u Y + a b N`, and
  `discriminant_eq` identifies the discriminant with `(a q − b p)²`;
* `gcd_factors_of_linear_combination`: when `N = p q` and `a, b` are coprime to
  `N`, the gcds `gcd (a q) N` and `gcd (b p) N` recover `q` and `p` exactly;
* `eq_prime_or_prime_of_dvd_semiprime`: every divisor strictly between `1` and a
  semiprime is one of the two prime factors;
* `recoverFactors`: the procedure that takes the integer square root of the
  discriminant, reads off the two roots `(u ± √(u² − 4abN)) / 2` and returns the
  gcds with `N`; `recoverFactors_of_le`, `recoverFactors_of_ge` and
  `recoverFactors_correct` prove that it returns `(q, p)` or `(p, q)`.

## Boundary

Candidate validation, recovery with signed coefficients, and the prime case
remain open. For example, with `N = 15`, `a = 2`, `b = 7` and `u = 47`,
the discriminant is `37²` and the returned gcds are `(3, 5)`, even though
the two admissible combinations are `31` and `41`.
`recoveryCost` models the growth of the stated bit-operation bound.
The cost of executing the square root and gcd operations is unverified.
-/

set_option autoImplicit false

namespace Qatlib.Papers.IntegerFactor21.MainResults.NumberTheory

open Qatlib.Papers.IntegerFactor21.MainResults.Notation

open Polynomial

/-! ## Vieta: `aq` and `bp` are the roots of `Y² − uY + abN` -/

/-- The constant term of the source quadratic is `abN` when `N = pq`. -/
theorem quadratic_constant_eq (a b p q N : ℤ) (hN : N = p * q) :
    (a * q) * (b * p) = a * b * N := by
  subst hN
  ring

/-- Lemma 2.4 (root property): `aq` is a root of `Y² − uY + abN`. -/
theorem root_aq (a b p q N u : ℤ) (hN : N = p * q) (hu : u = a * q + b * p) :
    (a * q) ^ 2 - u * (a * q) + a * b * N = 0 := by
  subst hN hu
  ring

/-- Lemma 2.4 (root property): `bp` is a root of `Y² − uY + abN`. -/
theorem root_bp (a b p q N u : ℤ) (hN : N = p * q) (hu : u = a * q + b * p) :
    (b * p) ^ 2 - u * (b * p) + a * b * N = 0 := by
  subst hN hu
  ring

/-- A valid candidate `u = aq + bp` makes the discriminant of the source
quadratic the square of `aq − bp`. -/
theorem discriminant_eq (a b p q u : ℤ) (hu : u = a * q + b * p) :
    u ^ 2 - 4 * (a * b * (p * q)) = (a * q - b * p) ^ 2 := by
  subst hu
  ring

/-! ## Recovering `p` and `q` by gcd -/

/-- Lemma 2.4 (factor recovery): if `N = pq` with `p, q` prime and
`gcd (a, N) = gcd (b, N) = 1`, then `gcd (a q) N = q` and `gcd (b p) N = p`.
Thus the algorithm recovers both factors from the roots `aq`, `bp`. -/
theorem gcd_factors_of_linear_combination
    {N p q a b : ℕ} (hN : N = p * q)
    (ha : Nat.Coprime a N) (hb : Nat.Coprime b N) :
    Nat.gcd N (a * q) = q ∧ Nat.gcd N (b * p) = p := by
  constructor
  · rw [hN] at ha ⊢
    rw [Nat.gcd_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd ha (Dvd.intro p (by rw [mul_comm]))
  · rw [hN] at hb ⊢
    rw [Nat.gcd_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd hb (Dvd.intro q rfl)

/-- Any divisor strictly between `1` and a semiprime `N = pq` is one of the
two prime factors.  This is the step that turns the gcds of
`gcd_factors_of_linear_combination` into the actual factors. -/
theorem eq_prime_or_prime_of_dvd_semiprime
    {N p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hN : N = p * q)
    (hdvd : d ∣ N) (h1 : 1 < d) (hNlt : d < N) :
    d = p ∨ d = q := by
  subst hN
  -- `d` has a prime factor `r`, and `r ∣ p*q` forces `r = p` or `r = q`.
  rcases Nat.exists_prime_and_dvd (by omega : d ≠ 1) with ⟨r, hrprime, hrdvd⟩
  have hrdiv : r ∣ p * q := hrdvd.trans hdvd
  rcases hrprime.dvd_mul.mp hrdiv with hrp | hrq
  · -- `r = p`, so `p ∣ d` and `d = p * e` with `e ∣ q`.
    have hrd : r = p := (Nat.dvd_prime hp).mp hrp |>.resolve_left hrprime.ne_one
    have hpdvd : p ∣ d := hrd ▸ hrdvd
    obtain ⟨e, rfl⟩ : ∃ e, d = p * e := ⟨d / p, (Nat.mul_div_cancel' hpdvd).symm⟩
    have heq : e ∣ q := by
      have h := hdvd
      rw [Nat.mul_dvd_mul_iff_left hp.pos] at h
      exact h
    rcases (Nat.dvd_prime hq).mp heq with rfl | rfl
    · left; rw [mul_one]
    · exfalso; omega
  · -- `r = q`, so `q ∣ d` and `d = q * e` with `e ∣ p`.
    have hrd : r = q := (Nat.dvd_prime hq).mp hrq |>.resolve_left hrprime.ne_one
    have hqdvd : q ∣ d := hrd ▸ hrdvd
    obtain ⟨e, rfl⟩ : ∃ e, d = q * e := ⟨d / q, (Nat.mul_div_cancel' hqdvd).symm⟩
    have hep : e ∣ p := by
      have h := hdvd
      rw [mul_comm p q] at h
      rw [Nat.mul_dvd_mul_iff_left hq.pos] at h
      exact h
    rcases (Nat.dvd_prime hp).mp hep with he | he
    · right; rw [he, mul_one]
    · exfalso; rw [he, mul_comm q p] at hNlt; omega

/-! ## The test-and-recover procedure -/

/-- The discriminant computed in the naturals, with subtraction truncated
at zero. For a valid candidate this is the nonnegative integer discriminant. -/
def recoveryDiscriminant (N a b u : ℕ) : ℕ := u * u - 4 * a * b * N

/-- The truncated square root of the natural discriminant. For `N = pq` and
`u = aq + bp` it equals `|aq − bp|`. -/
def recoveryRootGap (N a b u : ℕ) : ℕ := (recoveryDiscriminant N a b u).sqrt

/-- The candidate roots obtained by natural-number arithmetic from the
discriminant. They are the exact roots when `u = aq + bp` and `N = pq`. -/
def recoveryRoots (N a b u : ℕ) : ℕ × ℕ :=
  ((u + recoveryRootGap N a b u) / 2, (u - recoveryRootGap N a b u) / 2)

/-- The gcds of `N` with the two candidate roots. The recovery theorems
apply when the supplied candidate has the required linear-combination form. -/
def recoverFactors (N a b u : ℕ) : ℕ × ℕ :=
  (Nat.gcd N (recoveryRoots N a b u).1, Nat.gcd N (recoveryRoots N a b u).2)

/-- For `N = pq` and `u = aq + bp` with `bp ≤ aq`, the discriminant is the square
of `aq − bp`. -/
theorem recoveryDiscriminant_eq_sq_of_le {N p q a b : ℕ} (hN : N = p * q)
    (hle : b * p ≤ a * q) :
    recoveryDiscriminant N a b (a * q + b * p) = (a * q - b * p) ^ 2 := by
  have h1 : (a * q + b * p) * (a * q + b * p)
      = (a * q - b * p) ^ 2 + 4 * (a * q) * (b * p) := by
    obtain ⟨k, hk⟩ : ∃ k, a * q = k + b * p := ⟨a * q - b * p, by omega⟩
    rw [hk]
    simp only [Nat.add_sub_cancel]
    ring
  have h2 : 4 * a * b * N = 4 * (a * q) * (b * p) := by rw [hN]; ring
  rw [recoveryDiscriminant, h2, h1]
  omega

/-- For `N = pq` and `u = aq + bp` with `aq ≤ bp`, the discriminant is the square
of `bp − aq`. -/
theorem recoveryDiscriminant_eq_sq_of_ge {N p q a b : ℕ} (hN : N = p * q)
    (hge : a * q ≤ b * p) :
    recoveryDiscriminant N a b (a * q + b * p) = (b * p - a * q) ^ 2 := by
  have h1 : (a * q + b * p) * (a * q + b * p)
      = (b * p - a * q) ^ 2 + 4 * (a * q) * (b * p) := by
    obtain ⟨k, hk⟩ : ∃ k, b * p = k + a * q := ⟨b * p - a * q, by omega⟩
    rw [hk]
    simp only [Nat.add_sub_cancel]
    ring
  have h2 : 4 * a * b * N = 4 * (a * q) * (b * p) := by rw [hN]; ring
  rw [recoveryDiscriminant, h2, h1]
  omega

/-- The integer square root of the discriminant is `aq − bp` when `bp ≤ aq`. -/
theorem recoveryRootGap_of_le {N p q a b : ℕ} (hN : N = p * q)
    (hle : b * p ≤ a * q) :
    recoveryRootGap N a b (a * q + b * p) = a * q - b * p := by
  rw [recoveryRootGap, recoveryDiscriminant_eq_sq_of_le hN hle, Nat.sqrt_eq']

/-- The integer square root of the discriminant is `bp − aq` when `aq ≤ bp`. -/
theorem recoveryRootGap_of_ge {N p q a b : ℕ} (hN : N = p * q)
    (hge : a * q ≤ b * p) :
    recoveryRootGap N a b (a * q + b * p) = b * p - a * q := by
  rw [recoveryRootGap, recoveryDiscriminant_eq_sq_of_ge hN hge, Nat.sqrt_eq']

/-- **Lemma 2.4 (recovery, first orientation).**  For a semiprime `N = pq` with
`a, b` coprime to `N` and `u = aq + bp` with `bp ≤ aq`, the procedure returns
`(q, p)`: the larger root is `aq`, the smaller root is `bp`. -/
theorem recoverFactors_of_le {N p q a b : ℕ} (hN : N = p * q)
    (ha : Nat.Coprime a N) (hb : Nat.Coprime b N) (hle : b * p ≤ a * q) :
    recoverFactors N a b (a * q + b * p) = (q, p) := by
  have hg := recoveryRootGap_of_le hN hle
  have hsub : a * q - b * p + b * p = a * q := by omega
  have hroot1 : (recoveryRoots N a b (a * q + b * p)).1 = a * q := by
    simp only [recoveryRoots, hg]
    omega
  have hroot2 : (recoveryRoots N a b (a * q + b * p)).2 = b * p := by
    simp only [recoveryRoots, hg]
    omega
  obtain ⟨h1, h2⟩ := gcd_factors_of_linear_combination hN ha hb
  have hunfold : recoverFactors N a b (a * q + b * p)
      = (Nat.gcd N (a * q), Nat.gcd N (b * p)) := by
    rw [recoverFactors, hroot1, hroot2]
  rw [hunfold, h1, h2]

/-- **Lemma 2.4 (recovery, second orientation).**  For a semiprime `N = pq` with
`a, b` coprime to `N` and `u = aq + bp` with `aq ≤ bp`, the procedure returns
`(p, q)`: the larger root is `bp`, the smaller root is `aq`. -/
theorem recoverFactors_of_ge {N p q a b : ℕ} (hN : N = p * q)
    (ha : Nat.Coprime a N) (hb : Nat.Coprime b N) (hge : a * q ≤ b * p) :
    recoverFactors N a b (a * q + b * p) = (p, q) := by
  have hg := recoveryRootGap_of_ge hN hge
  have hsub : b * p - a * q + a * q = b * p := by omega
  have hroot1 : (recoveryRoots N a b (a * q + b * p)).1 = b * p := by
    simp only [recoveryRoots, hg]
    omega
  have hroot2 : (recoveryRoots N a b (a * q + b * p)).2 = a * q := by
    simp only [recoveryRoots, hg]
    omega
  obtain ⟨h1, h2⟩ := gcd_factors_of_linear_combination hN ha hb
  have hunfold : recoverFactors N a b (a * q + b * p)
      = (Nat.gcd N (b * p), Nat.gcd N (a * q)) := by
    rw [recoverFactors, hroot1, hroot2]
  rw [hunfold, h1, h2]

/-- On a candidate of the form `u = aq + bp` for `N = pq` with
`a, b` coprime to `N`, `recoverFactors N a b u` returns the factor pair
`(q, p)` or `(p, q)`. -/
theorem recoverFactors_correct {N p q a b : ℕ} (hN : N = p * q)
    (ha : Nat.Coprime a N) (hb : Nat.Coprime b N) :
    recoverFactors N a b (a * q + b * p) = (q, p) ∨
      recoverFactors N a b (a * q + b * p) = (p, q) := by
  rcases le_total (b * p) (a * q) with hle | hge
  · exact Or.inl (recoverFactors_of_le hN ha hb hle)
  · exact Or.inr (recoverFactors_of_ge hN ha hb hge)

/-- For `N = pq` and coprime coefficients, the pair returned on
`a * q + b * p` multiplies back to `N`. -/
theorem recoverFactors_mul_eq {N p q a b : ℕ} (hN : N = p * q)
    (ha : Nat.Coprime a N) (hb : Nat.Coprime b N) :
    (recoverFactors N a b (a * q + b * p)).1 * (recoverFactors N a b (a * q + b * p)).2
      = N := by
  rcases recoverFactors_correct hN ha hb with h | h
  · rw [h, hN]; ring
  · rw [h, hN]

/-! ## Cost vocabulary -/

/-- A numerical expression of the growth order `lg N · lg lg N` stated
in Lemma 2.4. -/
def recoveryCost (N : ℕ) : ℕ := lg N * (Nat.log 2 (lg N + 1) + 1)

/-- The model expression `recoveryCost N` is at most `4 * (lg N)²`. -/
theorem recoveryCost_le_sq (N : ℕ) :
    recoveryCost N ≤ 4 * lg N * lg N := by
  unfold recoveryCost
  have h1 : 1 ≤ lg N := by
    unfold lg
    omega
  have h2 : Nat.log 2 (lg N + 1) ≤ lg N + 1 := Nat.log_le_self 2 (lg N + 1)
  nlinarith

end Qatlib.Papers.IntegerFactor21.MainResults.NumberTheory
