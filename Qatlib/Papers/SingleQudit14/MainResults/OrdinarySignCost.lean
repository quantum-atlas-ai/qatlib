/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQudit14.MainResults.PermutationSigns

@[expose] public section

/-!
# Query cost changes if parity means the ordinary sign

On the promised inputs of arXiv:1403.5861v3, the two-query classical
lower bound concerns orientation. For ordinary permutation sign, a
four-level register still requires two queries, five levels require none,
and six levels require one. Here sign is the usual homomorphism to the
units of the integers, computed through transpositions.
-/

set_option autoImplicit false

namespace Qatlib.Papers.SingleQudit14.MainResults

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs
open Equiv.Perm (sign sign_swap)

private theorem shift_sign {d : ℕ} [NeZero d] (a : ZMod d) :
    sign (rotPerm a) = sign (rotPerm (1 : ZMod d)) ^ a.val := by
  have h (k : ℕ) : rotPerm (k : ZMod d) = (rotPerm (1 : ZMod d)) ^ k := by
    induction k with
    | zero =>
      ext x
      simp
    | succ k ih =>
      rw [pow_succ, ← ih]
      ext x
      simp [add_comm, add_left_comm]
  rw [← map_pow, ← h, ZMod.natCast_zmod_val]

private theorem reflected_sign {d : ℕ} [NeZero d] (c : ZMod d) :
    sign (reflPerm c) = sign (rotPerm c) * sign (reflPerm (0 : ZMod d)) := by
  have h : reflPerm c = rotPerm c * reflPerm 0 := by
    ext x
    simp [sub_eq_add_neg, add_comm]
  rw [h, map_mul]

/-- On four levels any single classical evaluation can be matched by a
reflection of the opposite sign. -/
theorem ququart_no_one_value_sign (x : ZMod 4) :
    ∃ f g : Equiv.Perm (ZMod 4),
      IsPositiveCyclic f ∧ IsNegativeCyclic g ∧ f x = g x ∧ sign f = 1 ∧ sign g = -1 := by
  refine ⟨rotPerm 0, reflPerm (2 * x), ⟨0, rfl⟩, ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · simp only [rotPerm_apply, reflPerm_apply]
    ring
  · rw [shift_sign]
    simp
  · have h : reflPerm (2 * x) = rotPerm x * reflPerm 0 * (rotPerm x)⁻¹ := by
      ext i
      change 2 * x - i = 0 - (i - x) + x
      ring
    have hr : reflPerm (0 : ZMod 4) = Equiv.swap 1 3 := by
      apply Equiv.ext
      decide
    rw [h, hr, map_mul, map_mul, sign_swap (by decide), map_inv]
    simp

/-- On five levels a rotation is a power of a five-cycle. A reflection is
a rotation times a pair of disjoint swaps. The constant leaf therefore
returns the ordinary sign exactly without evaluating the permutation. -/
theorem five_level_zero_query (f : Equiv.Perm (ZMod 5))
    (hf : IsPositiveCyclic f ∨ IsNegativeCyclic f) :
    run f (QueryTree.leaf (1 : ℤˣ)) = (sign f, 0) := by
  have hs : sign (rotPerm (1 : ZMod 5)) = 1 := by
    have h : rotPerm (1 : ZMod 5) =
        Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 := by
      apply Equiv.ext
      decide
    rw [h, map_mul, map_mul, map_mul, sign_swap (by decide), sign_swap (by decide),
      sign_swap (by decide), sign_swap (by decide)]
    simp
  have hr : sign (reflPerm (0 : ZMod 5)) = 1 := by
    have h : reflPerm (0 : ZMod 5) = Equiv.swap 1 4 * Equiv.swap 2 3 := by
      apply Equiv.ext
      decide
    rw [h, map_mul, sign_swap (by decide), sign_swap (by decide)]
    simp
  rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [shift_sign, hs, one_pow]
    rfl
  · rw [reflected_sign, hr, shift_sign, hs, one_pow, one_mul]
    rfl

/-- On six levels the sign is the parity of the image of address zero.
The tree observes that address exactly once. -/
theorem six_level_one_query (f : Equiv.Perm (ZMod 6))
    (hf : IsPositiveCyclic f ∨ IsNegativeCyclic f) :
    run f (.ask 0 fun a => .leaf ((-1 : ℤˣ) ^ a.val)) = (sign f, 1) := by
  have hs : sign (rotPerm (1 : ZMod 6)) = -1 := by
    have h : rotPerm (1 : ZMod 6) =
        Equiv.swap 0 5 * Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 *
          Equiv.swap 0 1 := by
      apply Equiv.ext
      decide
    rw [h, map_mul, map_mul, map_mul, map_mul, sign_swap (by decide), sign_swap (by decide),
      sign_swap (by decide), sign_swap (by decide), sign_swap (by decide)]
    simp
  have hr : sign (reflPerm (0 : ZMod 6)) = 1 := by
    have h : reflPerm (0 : ZMod 6) = Equiv.swap 1 5 * Equiv.swap 2 4 := by
      apply Equiv.ext
      decide
    rw [h, map_mul, sign_swap (by decide), sign_swap (by decide)]
    simp
  rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [shift_sign, hs]
    simp [run]
  · rw [reflected_sign, hr, shift_sign, hs, mul_one]
    simp [run]

/-- A constant guess cannot classify ordinary sign in dimension six, even
on the positive family alone. -/
theorem six_level_no_constant : ¬ ∃ b : ℤˣ, ∀ a : ZMod 6, b = sign (rotPerm a) := by
  rintro ⟨b, h⟩
  have hv (a : ZMod 6) : (-1 : ℤˣ) ^ a.val = sign (rotPerm a) := by
    have hq := congrArg Prod.fst (six_level_one_query (rotPerm a) (Or.inl ⟨a,rfl⟩))
    simpa [run] using hq
  have he := (hv 0).trans ((h 0).symm.trans ((h 1).trans (hv 1).symm))
  exact (by decide : (-1 : ℤˣ) ^ (0 : ZMod 6).val ≠ (-1 : ℤˣ) ^ (1 : ZMod 6).val) he

/-- On the promised family, the adjacent values at zero and one reconstruct
the entire permutation. This also gives the matching sign upper bound at
four levels. -/
theorem adjacent_reconstruction {d : ℕ} [NeZero d] (hd : 3 ≤ d) (f : Equiv.Perm (ZMod d))
    (hf : IsPositiveCyclic f ∨ IsNegativeCyclic f) :
    run f (.ask 0 fun a => .ask 1 fun b => .leaf
      (if b - a = 1 then rotPerm a else reflPerm a)) = (f, 2) := by
  rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · simp [run]
  · have h : a - 1 - a = -1 := by abel
    simp [run, h, (one_ne_neg_one hd).symm]

end Qatlib.Papers.SingleQudit14.MainResults
