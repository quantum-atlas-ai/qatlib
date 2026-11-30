/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Classical screens before order finding

The half-exponent screen in [Donis-Vela and García-Escartín, Algorithm 1 and §III](
https://arxiv.org/abs/1711.02616v1) is separated from the Jacobi-symbol comparison
and the Miller–Rabin test. The tests operate on actual residues. The cardinality
lemmas apply to a specified finite population sampled uniformly with replacement.
The repeated-pass bound takes a one-base fraction bound for that same population.
-/

@[expose] public section

namespace Qatlib.Concepts.PrimeOrderTest

/-- Decide the small and even modulus cases before requesting an odd-modulus trial. -/
def preliminaryVerdict (n : ℕ) : Option Bool :=
  if n = 2 then some true else if n < 2 ∨ n % 2 = 0 then some false else none

/-- The proper representative range and unit test in the odd-modulus trial. -/
def trialBase (n a : ℕ) : Bool :=
  decide (2 < n ∧ n % 2 = 1 ∧ 1 < a ∧ a < n ∧ Nat.Coprime a n)

/-- Fermat's exponent test on a residue. -/
def fermatPass {n : ℕ} (a : ZMod n) : Bool :=
  decide (a ^ (n - 1) = 1)

/-- The half-exponent value used by the order-finding trial. -/
def halfPower {n : ℕ} (a : ZMod n) : ZMod n :=
  a ^ ((n - 1) / 2)

/-- The half-exponent screen checks either sign in the residue ring. -/
def halfPowerPass {n : ℕ} (a : ZMod n) : Bool :=
  decide (halfPower a = 1 ∨ halfPower a = -1)

/-- The Euler–Jacobi screen compares the half-power to the Jacobi symbol of the
actual integer representative. -/
def jacobiPass (n a : ℕ) : Bool :=
  trialBase n a && decide (halfPower (a : ZMod n) = (jacobiSym a n : ZMod n))

/-- A passing Jacobi comparison also passes the two-sign half-exponent screen. -/
theorem half_power_pass_of_jacobi_pass {n a : ℕ} (h : jacobiPass n a = true) :
    halfPowerPass (a : ZMod n) = true := by
  have hh := Bool.and_eq_true_iff.mp h
  have hdom : 2 < n ∧ n % 2 = 1 ∧ 1 < a ∧ a < n ∧ Nat.Coprime a n :=
    of_decide_eq_true hh.1
  have hg : (a : ℤ).gcd (n : ℤ) = 1 := by
    simpa [Int.gcd] using hdom.2.2.2.2
  have hv : halfPower (a : ZMod n) = (jacobiSym a n : ZMod n) := of_decide_eq_true hh.2
  apply decide_eq_true
  rcases jacobiSym.eq_one_or_neg_one hg with hj | hj
  · exact Or.inl (by simpa [hj] using hv)
  · exact Or.inr (by simpa [hj] using hv)

/-- Strip powers of two with successive halving, stopping at zero or an odd integer. -/
def stripTwos (m : ℕ) : ℕ × ℕ :=
  if h : 0 < m ∧ 2 ∣ m then
    let half := stripTwos (m / 2)
    (half.1 + 1, half.2)
  else (0, m)
termination_by m
decreasing_by exact Nat.div_lt_self h.1 (by decide)

/-- Repeated halving splits any positive integer into an odd factor and a power of two. -/
private theorem strip_twos_spec (m : ℕ) (hm : 0 < m) :
    (stripTwos m).2 * 2 ^ (stripTwos m).1 = m ∧ ¬2 ∣ (stripTwos m).2 := by
  rw [stripTwos]
  split
  · rename_i h
    have hmul := Nat.div_mul_cancel h.2
    have hhalf : 0 < m / 2 := by omega
    obtain ⟨hprod, hodd⟩ := strip_twos_spec (m / 2) hhalf
    exact ⟨by simpa only [pow_succ, ← Nat.mul_assoc, hprod] using hmul, hodd⟩
  · rename_i h
    simp only [pow_zero, Nat.mul_one, true_and]
    exact fun he => h ⟨hm, he⟩
termination_by m
decreasing_by exact Nat.div_lt_self hm (by decide)

/-- Number of powers of two stripped from the exponent. -/
def twoAdicExponent (n : ℕ) : ℕ := (stripTwos (n - 1)).1

/-- The exponent left after removing the two-primary part of `n - 1`. -/
def oddExponent (n : ℕ) : ℕ := (stripTwos (n - 1)).2

/-- For a modulus larger than one, the computed exponent decomposition is exact and
the residual exponent is odd. -/
theorem exponent_decomposition {n : ℕ} (hn : 1 < n) :
    oddExponent n * 2 ^ twoAdicExponent n = n - 1 ∧ ¬2 ∣ oddExponent n :=
  strip_twos_spec (n - 1) (by omega)

/-- Strong pass on the actual residue, with the indices of the squaring chain bounded. -/
def strongPass {n : ℕ} (a : ZMod n) : Bool :=
  decide (a ^ oddExponent n = 1 ∨
    ∃ j : Fin (twoAdicExponent n), a ^ (oddExponent n * 2 ^ (j : ℕ)) = -1)

/-- Miller–Rabin pass on the guarded integer trial domain. -/
def millerRabinPass (n a : ℕ) : Bool := trialBase n a && strongPass (a : ZMod n)

/-- Squaring the half-power recovers the full exponent whenever the latter is even. -/
private theorem half_power_square {n : ℕ} (a : ZMod n) (heven : 2 ∣ n - 1) :
    halfPower a ^ 2 = a ^ (n - 1) := by
  rw [halfPower, ← pow_mul, Nat.div_mul_cancel heven]

/-- Either sign at half exponent implies the full Fermat congruence. -/
theorem fermat_pass_of_half_power_pass {n : ℕ} {a : ZMod n} (heven : 2 ∣ n - 1)
    (h : halfPowerPass a = true) : fermatPass a = true := by
  have hh : halfPower a = 1 ∨ halfPower a = -1 := of_decide_eq_true h
  apply decide_eq_true
  rcases hh with hp | hm
  · rw [← half_power_square a heven, hp, one_pow]
  · rw [← half_power_square a heven, hm, neg_one_sq]

/-- Every strong pass is a Fermat pass, including over a ring with zero divisors. -/
theorem fermat_pass_of_strong_pass {n : ℕ} (hn : 1 < n) {a : ZMod n}
    (h : strongPass a = true) : fermatPass a = true := by
  have hh : a ^ oddExponent n = 1 ∨
      ∃ j : Fin (twoAdicExponent n), a ^ (oddExponent n * 2 ^ (j : ℕ)) = -1 :=
    of_decide_eq_true h
  apply decide_eq_true
  rw [← (exponent_decomposition hn).1, pow_mul]
  rcases hh with h1 | ⟨j, hj⟩
  · rw [h1, one_pow]
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt j.isLt)
    rw [ht, pow_add, pow_succ, pow_mul, pow_mul, ← pow_mul a, hj, neg_one_sq, one_pow]

/-- A squaring chain ending at one in a domain starts at one or encounters minus one. -/
private theorem strong_chain_of_pow_eq_one {R : Type*} [CommRing R] [IsDomain R]
    (a : R) (s : ℕ) (h : a ^ (2 ^ s) = 1) :
    a = 1 ∨ ∃ j : Fin s, a ^ (2 ^ (j : ℕ)) = -1 := by
  induction s with
  | zero => exact Or.inl (by simpa using h)
  | succ s ih =>
    have hs : (a ^ (2 ^ s)) ^ 2 = 1 ^ 2 := by rw [one_pow, ← pow_mul, ← pow_succ]; exact h
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hyes | hneg
    · rcases ih hyes with ha | ⟨j, hj⟩
      · exact Or.inl ha
      · exact Or.inr ⟨j.castSucc, hj⟩
    · exact Or.inr ⟨Fin.last s, hneg⟩

/-- A nonzero residue at a prime modulus passes the strong test. -/
theorem strong_pass_prime {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    strongPass a = true := by
  have hs : (a ^ oddExponent p) ^ (2 ^ twoAdicExponent p) = 1 := by
    rw [← pow_mul, (exponent_decomposition (Fact.out : p.Prime).one_lt).1]
    exact ZMod.pow_card_sub_one_eq_one ha
  apply decide_eq_true
  rcases strong_chain_of_pow_eq_one _ _ hs with h | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, by simpa only [pow_mul] using hj⟩

/-- Counts the passing tapes as functions into the subtype of passing bases. -/
theorem card_all_passing {B : Type*} [Fintype B] (passes : B → Bool) (k : ℕ) :
    Fintype.card {f : Fin k → B // ∀ j, passes (f j) = true} =
      Fintype.card {b : B // passes b = true} ^ k := by
  classical
  let e : {f : Fin k → B // ∀ j, passes (f j) = true} ≃ (Fin k → {b : B // passes b = true}) :=
    { toFun := fun f j => ⟨f.1 j, f.2 j⟩
      invFun := fun g => ⟨fun j => (g j).1, fun j => (g j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (by simp)

/-- The probability that all uniformly sampled bases pass is the one-base fraction to the
power of the number of draws. The population is taken with replacement. -/
theorem all_passing_fraction {B : Type*} [Fintype B] (passes : B → Bool) (k : ℕ) :
    (Fintype.card {f : Fin k → B // ∀ j, passes (f j) = true} : ℝ) /
      Fintype.card (Fin k → B) =
    ((Fintype.card {b : B // passes b = true} : ℝ) / Fintype.card B) ^ k := by
  rw [card_all_passing, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, div_pow]

/-- A one-base bound `q` gives a frequentist all-pass bound `q^k` for a fixed input modulus. -/
theorem all_passing_fraction_le {B : Type*} [Fintype B] (passes : B → Bool) (k : ℕ) (q : ℝ)
    (hq : (Fintype.card {b : B // passes b = true} : ℝ) / Fintype.card B ≤ q) :
    (Fintype.card {f : Fin k → B // ∀ j, passes (f j) = true} : ℝ) /
      Fintype.card (Fin k → B) ≤ q ^ k := by
  rw [all_passing_fraction]
  exact pow_le_pow_left₀ (by positivity) hq _

/-- The conditional mass of any passing base is reciprocal to the number of survivors.
The named base witnesses a nonzero conditioning event. -/
theorem conditional_survivor_mass {B : Type*} [Fintype B] (passes : B → Bool)
    (b : B) (hb : passes b = true) :
    (1 / (Fintype.card B : ℝ)) /
      ((Fintype.card {c : B // passes c = true} : ℝ) / Fintype.card B) =
        1 / (Fintype.card {c : B // passes c = true} : ℝ) := by
  have : Nonempty B := ⟨b⟩
  have : Nonempty {c : B // passes c = true} := ⟨⟨b, hb⟩⟩
  have hB : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have hS : (Fintype.card {c : B // passes c = true} : ℝ) ≠ 0 := by positivity
  field_simp

end Qatlib.Concepts.PrimeOrderTest
