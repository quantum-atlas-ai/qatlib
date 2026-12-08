/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Checking a generator by the factors of p−1

[RieffelPolak2014], §8.6.1, p. 172. For a nonzero residue modulo a prime,
test its (p−1)/q powers for the distinct prime divisors q of p−1.
-/

@[expose] public section

namespace Qatlib.Papers.RieffelPolak14

/-- Finite modular-exponentiation test for full multiplicative order. -/
def primitiveCheck (p : ℕ) (a : ZMod p) : Bool :=
  (p - 1).primeFactorsList.all (fun q => decide (a ^ ((p - 1) / q) ≠ 1))

/-- The test accepts exactly the primitive roots, including p=2. -/
theorem primitive_check_iff (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    primitiveCheck p a = true ↔ IsPrimitiveRoot a (p - 1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hpos : 0 < p - 1 := by omega
  simp only [primitiveCheck, List.all_eq_true, decide_eq_true_eq,
    ← Nat.mem_primeFactors_iff_mem_primeFactorsList]
  constructor
  · intro h
    have ho : orderOf a = p - 1 := orderOf_eq_of_pow_and_pow_div_prime hpos
      (ZMod.pow_card_sub_one_eq_one ha) (fun q hq hd =>
        h q (Nat.mem_primeFactors.mpr ⟨hq, hd, hpos.ne'⟩))
    rw [← ho]
    exact IsPrimitiveRoot.orderOf a
  · intro h q hq heq
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    have hd := h.dvd_of_pow_eq_one _ heq
    have hsmall := Nat.div_lt_self hpos hprime.one_lt
    have hquot : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd hpos hdiv) hprime.pos
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd hquot hd)

end Qatlib.Papers.RieffelPolak14
