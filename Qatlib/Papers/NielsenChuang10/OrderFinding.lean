/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum

/-!
# Uniform order-finding trials modulo 21

[NielsenChuang2010], Theorem 5.3 and Theorem A4.13 concern a uniform choice among
coprime residues. We count their actual multiplicative orders. The corrected
lower bound is attained in this example with two distinct prime factors.
-/

@[expose] public section

namespace Qatlib.Papers.NielsenChuang10.OrderFinding

/-- Canonical representatives of the invertible residues modulo 21. -/
def unitBases : Finset (Fin 21) := Finset.univ.filter fun x => x.val.Coprime 21

/-- The even-order and nontrivial half-power event in the printed bound. -/
noncomputable def successfulBases : Finset (Fin 21) := unitBases.filter fun x =>
  let b : ZMod 21 := x.val
  let r := orderOf b
  r % 2 = 0 ∧ b ^ (r / 2) ≠ -1

/-- Candidate orders from the divisors of the group exponent six. -/
private def trialOrder (b : ZMod 21) : ℕ :=
  if b = 1 then 1 else if b ^ 2 = 1 then 2 else if b ^ 3 = 1 then 3 else 6

/-- Each coprime residue satisfies the minimal positive period certificate. -/
private theorem certified_order (x : Fin 21) (hx : x ∈ unitBases) :
    orderOf (x.val : ZMod 21) = trialOrder x.val := by
  have cert : ∀ y : Fin 21, y ∈ unitBases →
      0 < trialOrder y.val ∧ trialOrder y.val ≤ 6 ∧
      (y.val : ZMod 21) ^ trialOrder y.val = 1 ∧
      ∀ m : Fin 6, m.val < trialOrder y.val → 0 < m.val →
        (y.val : ZMod 21) ^ m.val ≠ 1 := by decide
  obtain ⟨hp, hb, he, hmin⟩ := cert x hx
  refine (orderOf_eq_iff hp).2 ⟨he, fun m hm hm' => ?_⟩
  exact hmin ⟨m, lt_of_lt_of_le hm hb⟩ hm hm'

/-- Exactly six of the twelve coprime representatives meet the order-finding condition. -/
theorem successful_base_counts : unitBases.card = 12 ∧ successfulBases.card = 6 := by
  refine ⟨by decide, ?_⟩
  unfold successfulBases
  calc
    _ = (unitBases.filter fun x =>
        trialOrder x.val % 2 = 0 ∧ (x.val : ZMod 21) ^ (trialOrder x.val / 2) ≠ -1).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro x hx
      simp only [certified_order x hx]
    _ = 6 := by decide

/-- The success fraction attains the corrected bound for two primes and violates Eq. (5.60). -/
theorem success_fraction_eq_half_lt_printed_bound :
    (successfulBases.card : ℚ) / unitBases.card = 1 / 2 ∧
    (successfulBases.card : ℚ) / unitBases.card < 1 - 1 / 2 ^ (21 : ℕ).primeFactors.card ∧
    1 - 1 / (2 : ℚ) ^ ((21 : ℕ).primeFactors.card - 1) ≤
      (successfulBases.card : ℚ) / unitBases.card := by
  have hm : (21 : ℕ).primeFactors.card = 2 := by
    rw [show 21 = 3 * 7 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (show Nat.Prime 3 by decide),
      Nat.Prime.primeFactors (show Nat.Prime 7 by decide)]
    decide
  rw [successful_base_counts.1, successful_base_counts.2, hm]
  norm_num

end Qatlib.Papers.NielsenChuang10.OrderFinding
