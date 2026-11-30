/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.IntegerFactor21.MainResults.NumberTheory.FactorRecovery
import Mathlib.Tactic.NormNum

open Qatlib.Papers.IntegerFactor21.MainResults.NumberTheory

/-! Ordinary `module` consumer checks for the Lemma 2.4 recovery: the integer
root and discriminant identities, the two recovery orientations on concrete
semiprimes, and direct evaluation of the procedure on `15 = 3 · 5`. -/

/-- On `N = 15`, `a = 2`, `b = 7`, `u = 31` the roots `aq = 10` and `bp = 21`
both annihilate the source quadratic. -/
example : (2 * 5 : ℤ) ^ 2 - 31 * (2 * 5) + 2 * 7 * 15 = 0 :=
  root_aq 2 7 3 5 15 31 rfl rfl

example : (7 * 3 : ℤ) ^ 2 - 31 * (7 * 3) + 2 * 7 * 15 = 0 :=
  root_bp 2 7 3 5 15 31 rfl rfl

/-- The discriminant `31² − 4 · 2 · 7 · 15 = 121` is the square `|10 − 21|²`. -/
example : (31 : ℤ) ^ 2 - 4 * (2 * 7 * (3 * 5)) = (2 * 5 - 7 * 3) ^ 2 :=
  discriminant_eq 2 7 3 5 31 rfl

/-- The gcds of `15` with `10` and `21` are `5` and `3`. -/
example : Nat.gcd 15 (2 * 5) = 5 ∧ Nat.gcd 15 (7 * 3) = 3 :=
  gcd_factors_of_linear_combination (a := 2) (b := 7) rfl (by decide) (by decide)

/-- Every divisor of `15` strictly between `1` and `15` is `3` or `5`. -/
example (d : ℕ) (hd : d ∣ 15) (h1 : 1 < d) (hlt : d < 15) : d = 3 ∨ d = 5 :=
  eq_prime_or_prime_of_dvd_semiprime (by decide) (by decide) rfl hd h1 hlt

/-- Since `2 · 5 ≤ 7 · 3`, the procedure returns `(p, q) = (3, 5)`. -/
example : recoverFactors 15 2 7 31 = (3, 5) :=
  recoverFactors_of_ge (p := 3) (q := 5) rfl (by decide) (by decide) (by norm_num)

/-- With `a = 7`, `b = 2` the roles swap: `7 · 5 ≥ 2 · 3` and `u = 41`, so the
procedure returns `(q, p) = (5, 3)`. -/
example : recoverFactors 15 7 2 41 = (5, 3) :=
  recoverFactors_of_le (p := 3) (q := 5) rfl (by decide) (by decide) (by norm_num)

/-- The discriminant and its square root evaluate to `121` and `11`. -/
example : recoveryDiscriminant 15 2 7 31 = 121 := by decide

/-- The integer square root of the discriminant is `11`. -/
theorem recoveryRootGap_31 : (11 : ℕ) = recoveryRootGap 15 2 7 31 := by
  rw [recoveryRootGap]
  exact (Nat.eq_sqrt' (a := 11) (n := recoveryDiscriminant 15 2 7 31)).2
    (by norm_num [recoveryDiscriminant])

/-- Both roots are recovered as `(21, 10)`. -/
example : recoveryRoots 15 2 7 31 = (21, 10) := by
  rw [recoveryRoots, ← recoveryRootGap_31]

/-- Direct evaluation of the procedure agrees with the proved orientation. -/
example : recoverFactors 15 2 7 31 = (3, 5) := by
  rw [recoverFactors, recoveryRoots, ← recoveryRootGap_31]
  decide
