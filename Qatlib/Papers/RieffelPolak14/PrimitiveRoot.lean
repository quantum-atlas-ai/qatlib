/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# A coprime base of deficient order

[RieffelPolak2014], §8.6.1, p. 172 proposes choosing a primitive root modulo a
prime by testing the base for coprimality to the group order. Modulo 11, the
base 3 passes this test and has order five.
-/

@[expose] public section

namespace Qatlib.Papers.RieffelPolak14.PrimitiveRoot

/-- At the prime 11 the coprime base 3 has order five and fails to generate all ten units. -/
theorem three_mod_eleven_not_primitive :
    Nat.Prime 11 ∧ Nat.Coprime 3 (11 - 1) ∧ orderOf (3 : ZMod 11) = 5 ∧
    ¬ IsPrimitiveRoot (3 : ZMod 11) (11 - 1) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : orderOf (3 : ZMod 11) = 5 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨by decide, by decide, h, ?_⟩
  rw [IsPrimitiveRoot.not_iff, h]
  decide

end Qatlib.Papers.RieffelPolak14.PrimitiveRoot
