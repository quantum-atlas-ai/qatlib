/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Group.WithOne.Basic
public import Qatlib.Papers.SemigroupDLP13.MainResults.PeriodicSemigroup.SourceMainResults

@[expose] public section

/-!
# Recovering a semigroup exponent from a cyclic logarithm

[BaninTsaban2013], Reduction 2.5, first shifts a supplied power into the cyclic part
and then calls a logarithm oracle there. With the initial index and period supplied,
we implement the first shift by binary search. The least cycle representative is
computed by a remainder, and subtracting the shift recovers an exponent even in the
transient part. The oracle must return a positive representative of the logarithm.
-/

set_option autoImplicit false

namespace Qatlib.Papers.SemigroupDLP13.MainResults

open Qatlib.Papers.SemigroupDLP13.MainResults.PeriodicSemigroup

/-- Binary search on a closed interval. The second result counts evaluations of the predicate. -/
def firstTrueIn (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        let result := if p mid then firstTrueIn p fuel lo mid
          else firstTrueIn p fuel (mid + 1) hi
        (result.1, result.2 + 1)
      else (lo, 0)

/-- For a monotone Boolean predicate true at the upper endpoint, the search returns the first
true index in the interval. A binary-depth fuel bound also bounds the number of tests. -/
theorem first_true_in_spec (p : ℕ → Bool)
    (hmono : ∀ a b, a ≤ b → p a = true → p b = true)
    (fuel lo hi : ℕ) (hle : lo ≤ hi) (hhi : p hi = true) (hgap : hi - lo < 2 ^ fuel) :
    let r := firstTrueIn p fuel lo hi
    lo ≤ r.1 ∧ r.1 ≤ hi ∧ p r.1 = true ∧
      (∀ i, lo ≤ i → i < r.1 → p i = false) ∧ r.2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero =>
      have heq : lo = hi := by
        simp only [pow_zero] at hgap
        omega
      subst hi
      dsimp only [firstTrueIn]
      exact ⟨le_rfl, le_rfl, hhi, fun i hi hlt => False.elim (by omega), le_rfl⟩
  | succ fuel ih =>
      by_cases hlt : lo < hi
      · rw [pow_succ] at hgap
        let mid := lo + (hi - lo) / 2
        have hmidlo : lo ≤ mid := by dsimp [mid]; omega
        have hmidhi : mid < hi := by dsimp [mid]; omega
        by_cases htest : p mid = true
        · have hhalf : mid - lo < 2 ^ fuel := by dsimp [mid]; omega
          have h := ih lo mid hmidlo htest hhalf
          simp only [firstTrueIn, hlt, ite_true, ← show mid = lo + (hi - lo) / 2 from rfl, htest]
          exact ⟨h.1, h.2.1.trans hmidhi.le, h.2.2.1, h.2.2.2.1,
            Nat.succ_le_succ h.2.2.2.2⟩
        · have hfalse : p mid = false := Bool.eq_false_of_not_eq_true htest
          have hhalf : hi - (mid + 1) < 2 ^ fuel := by dsimp [mid]; omega
          have h := ih (mid + 1) hi (by omega) hhi hhalf
          simp only [firstTrueIn, hlt, ite_true, ← show mid = lo + (hi - lo) / 2 from rfl,
            hfalse, Bool.false_eq_true, ite_false]
          refine ⟨(by omega : lo ≤ mid + 1).trans h.1, h.2.1, h.2.2.1, ?_,
            Nat.succ_le_succ h.2.2.2.2⟩
          intro i hi hri
          by_cases himid : i ≤ mid
          · exact Bool.eq_false_of_not_eq_true (fun hh => htest (hmono i mid himid hh))
          · exact h.2.2.2.1 i (by omega) hri
      · have heq : lo = hi := by omega
        subst hi
        simp only [firstTrueIn, lt_irrefl, ite_false]
        exact ⟨le_rfl, le_rfl, hhi, fun i hi hlt => False.elim (by omega), Nat.zero_le _⟩

variable {S : Type*} [Monoid S] [DecidableEq S]

/-- The membership test of Lemma 2.4 applied after shifting the target by `b` periods. -/
def shiftedInCycle (g h : S) (n b : ℕ) : Bool :=
  decide (g ^ n * (g ^ (b * n) * h) = g ^ (b * n) * h)

/-- On a power of the generator, the shifted membership test detects exactly the periodic tail. -/
theorem shifted_in_cycle_iff (g : S) {l n : ℕ} (hn : 0 < n) (hg : g ^ (l + n) = g ^ l)
    (hminL : ∀ j : ℕ, j < l → ∀ d : ℕ, 0 < d → g ^ (j + d) ≠ g ^ j) (x b : ℕ) :
    shiftedInCycle g (g ^ x) n b = true ↔ l ≤ b * n + x := by
  simp only [shiftedInCycle, ← pow_add, decide_eq_true_eq]
  constructor
  · intro he
    by_contra hh
    apply hminL (b * n + x) (by omega) n hn
    simpa only [Nat.add_comm (b * n + x) n] using he
  · intro hh
    obtain ⟨a, ha⟩ : ∃ a : ℕ, b * n + x = l + a := ⟨b * n + x - l, by omega⟩
    rw [ha, Nat.add_comm n, pow_add_period g hg a]

/-- Recover the exponent and record the number of membership tests. The supplied logarithm
function is called once, on the shifted target with the periodic generator fixed. -/
def recoverExponent (g h : S) (l n t : ℕ) (logarithm : S → ℕ) : ℕ × ℕ :=
  let search := firstTrueIn (shiftedInCycle g h n) (Nat.log 2 l + 1) 0 l
  let shifted := g ^ (search.1 * n) * h
  let k := (t * n + 1) * logarithm shifted
  (l + (k - l) % n - search.1 * n, search.2)

/-- The executed reduction returns an exponent of the supplied element and makes at most
`log₂(l) + 1` membership tests. A positive oracle logarithm represents every cyclic element,
including the cyclic neutral element, using ambient exponentiation. -/
theorem recover_exponent_correct (g h : S) (l n t : ℕ) (logarithm : S → ℕ)
    (hn : 0 < n) (hg : g ^ (l + n) = g ^ l) (ht : l < t * n)
    (hminL : ∀ j : ℕ, j < l → ∀ d : ℕ, 0 < d → g ^ (j + d) ≠ g ^ j)
    (hminN : ∀ d : ℕ, 0 < d → d < n → g ^ (l + d) ≠ g ^ l)
    (hlog : ∀ a ∈ cyclicPart g l n, 0 < logarithm a ∧
      (g ^ (t * n + 1)) ^ logarithm a = a)
    (htarget : ∃ x : ℕ, g ^ x = h) :
    g ^ (recoverExponent g h l n t logarithm).1 = h ∧
      (recoverExponent g h l n t logarithm).2 ≤ Nat.log 2 l + 1 := by
  obtain ⟨x, rfl⟩ := htarget
  let p := shiftedInCycle g (g ^ x) n
  have hp (b : ℕ) : p b = true ↔ l ≤ b * n + x := shifted_in_cycle_iff g hn hg hminL x b
  have hmono (a b : ℕ) (hab : a ≤ b) (ha : p a = true) : p b = true :=
    (hp b).2 ((hp a).1 ha |>.trans (Nat.add_le_add_right (Nat.mul_le_mul_right n hab) x))
  have hend : p l = true := by
    apply (hp l).2
    have hmul := Nat.mul_le_mul_left l (show 1 ≤ n by omega)
    rw [Nat.mul_one] at hmul
    omega
  let search := firstTrueIn p (Nat.log 2 l + 1) 0 l
  have hsearch := first_true_in_spec p hmono (Nat.log 2 l + 1) 0 l (Nat.zero_le l) hend
    (by simpa only [Nat.sub_zero] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) l)
  let b := search.1
  let shifted := g ^ (b * n) * g ^ x
  have hshift : shifted = g ^ (b * n + x) := (pow_add g _ _).symm
  have hb : l ≤ b * n + x := (hp b).1 hsearch.2.2.1
  have hmem : shifted ∈ cyclicPart g l n := by rw [hshift]; exact pow_mem_cyclicPart hn hg hb
  obtain ⟨hpos, hpow⟩ := hlog shifted hmem
  let k := (t * n + 1) * logarithm shifted
  have hk : g ^ k = shifted := (pow_mul g _ _).trans hpow
  have hkl : l ≤ k := by
    have hmul := Nat.mul_le_mul_left (t * n + 1) (show 1 ≤ logarithm shifted by omega)
    rw [Nat.mul_one] at hmul
    change l ≤ (t * n + 1) * logarithm shifted
    omega
  have hrep : g ^ (l + (k - l) % n) = shifted := by
    rw [← pow_l_mod g hg, Nat.add_sub_of_le hkl, hk]
  refine ⟨?_, hsearch.2.2.2.2⟩
  change g ^ (l + (k - l) % n - b * n) = g ^ x
  by_cases hzero : b = 0
  · simpa [hzero, shifted] using hrep
  · have hlt : b - 1 < b := by omega
    have hprevious : p (b - 1) = false := hsearch.2.2.2.1 _ (Nat.zero_le _) hlt
    have hbefore : (b - 1) * n + x < l := by
      by_contra hnlt
      exact Bool.false_ne_true (hprevious.symm.trans ((hp _).2 (by omega)))
    have hsplit : b * n = (b - 1) * n + n := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    let a : Fin n := ⟨(k - l) % n, Nat.mod_lt _ hn⟩
    let d : Fin n := ⟨b * n + x - l, by omega⟩
    have heq : a = d := (pow_l_injective (hg := hg) hminN) (by
      change g ^ (l + (k - l) % n) = g ^ (l + (b * n + x - l))
      rw [hrep, hshift, Nat.add_sub_of_le hb])
    have hvalues : (k - l) % n = b * n + x - l := congrArg Fin.val heq
    rw [show l + (k - l) % n - b * n = x by omega]

section Semigroup

variable {T : Type*} [Semigroup T]

/-- Positive semigroup powers, indexed from zero so that index `k` means exponent `k+1`. -/
def positivePower (g : T) : ℕ → T
  | 0 => g
  | k + 1 => positivePower g k * g

/-- Adjoining an identity preserves every positive power. -/
theorem coe_positive_power (g : T) (k : ℕ) :
    ((positivePower g k : T) : WithOne T) = (g : WithOne T) ^ (k + 1) := by
  induction k with
  | zero => simp [positivePower]
  | succ k ih =>
      rw [positivePower, WithOne.coe_mul, ih, pow_succ (g : WithOne T) (k + 1)]

/-- Equality of positive powers transports between the semigroup and its unit adjunction. -/
theorem with_one_power_eq_iff (g : T) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (g : WithOne T) ^ i = (g : WithOne T) ^ j ↔
      positivePower g (i - 1) = positivePower g (j - 1) := by
  have h (k : ℕ) (hk : 0 < k) : ((positivePower g (k - 1) : T) : WithOne T) = (g : WithOne T) ^ k := by
    rw [coe_positive_power, Nat.sub_add_cancel hk]
  rw [← h i hi, ← h j hj, WithOne.coe_inj]

/-- Run the reduction after adjoining an identity. Equality on the embedded elements is
computed from the semigroup's decidable equality. -/
def recoverSemigroupExponent [DecidableEq T] (g h : T) (l n t : ℕ)
    (logarithm : WithOne T → ℕ) : ℕ × ℕ :=
  @recoverExponent (WithOne T) inferInstance (inferInstanceAs (DecidableEq (Option T)))
    (g : WithOne T) (h : WithOne T) l n t logarithm

/-- The same executable reduction recovers a positive exponent in a semigroup. All minimality
premises about positive powers are stated in the semigroup. The logarithm oracle acts on the
embedded cyclic part of the unit adjunction. -/
theorem recover_semigroup_exponent_correct [DecidableEq T]
    (g h : T) (l n t : ℕ) (logarithm : WithOne T → ℕ)
    (hl : 0 < l) (hn : 0 < n) (ht : l < t * n)
    (hg : positivePower g (l + n - 1) = positivePower g (l - 1))
    (hminL : ∀ j : ℕ, 0 < j → j < l → ∀ d : ℕ, 0 < d →
      positivePower g (j + d - 1) ≠ positivePower g (j - 1))
    (hminN : ∀ d : ℕ, 0 < d → d < n →
      positivePower g (l + d - 1) ≠ positivePower g (l - 1))
    (hlog : ∀ a ∈ cyclicPart (g : WithOne T) l n, 0 < logarithm a ∧
      ((g : WithOne T) ^ (t * n + 1)) ^ logarithm a = a)
    (htarget : ∃ x : ℕ, positivePower g x = h) :
    let r := recoverSemigroupExponent g h l n t logarithm
    0 < r.1 ∧ positivePower g (r.1 - 1) = h ∧ r.2 ≤ Nat.log 2 l + 1 := by
  let : DecidableEq (WithOne T) := inferInstanceAs (DecidableEq (Option T))
  have hg' := (with_one_power_eq_iff g (by omega : 0 < l + n) hl).2 hg
  have hminL' (j : ℕ) (hj : j < l) (d : ℕ) (hd : 0 < d) :
      (g : WithOne T) ^ (j + d) ≠ (g : WithOne T) ^ j := by
    intro heq
    by_cases hj0 : j = 0
    · subst j
      simp only [Nat.zero_add, pow_zero] at heq
      have hh : ((positivePower g (d - 1) : T) : WithOne T) = (g : WithOne T) ^ d := by
        rw [coe_positive_power, Nat.sub_add_cancel hd]
      exact WithOne.one_ne_coe (hh.trans heq).symm
    · exact hminL j (by omega) hj d hd ((with_one_power_eq_iff g (by omega) (by omega)).1 heq)
  have hminN' (d : ℕ) (hd : 0 < d) (hlt : d < n) :
      (g : WithOne T) ^ (l + d) ≠ (g : WithOne T) ^ l :=
    fun heq => hminN d hd hlt ((with_one_power_eq_iff g (by omega) hl).1 heq)
  obtain ⟨x, hx⟩ := htarget
  have hx' : (g : WithOne T) ^ (x + 1) = (h : WithOne T) := by
    exact (coe_positive_power g x).symm.trans (congrArg (fun a : T => (a : WithOne T)) hx)
  let r := recoverSemigroupExponent g h l n t logarithm
  have hr := recover_exponent_correct (g : WithOne T) (h : WithOne T) l n t logarithm
    hn hg' ht hminL' hminN' hlog ⟨x + 1, hx'⟩
  have hk : 0 < r.1 := by
    by_contra hh
    have hzero : r.1 = 0 := by omega
    have hpow : (g : WithOne T) ^ r.1 = (h : WithOne T) := hr.1
    rw [hzero, pow_zero] at hpow
    exact WithOne.one_ne_coe hpow
  refine ⟨hk, WithOne.coe_injective ?_, hr.2⟩
  rw [coe_positive_power, Nat.sub_add_cancel hk]
  exact hr.1

end Semigroup

end Qatlib.Papers.SemigroupDLP13.MainResults
