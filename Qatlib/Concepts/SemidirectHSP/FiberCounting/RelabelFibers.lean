/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic

/-!
# Relabeling finite fibers

Composing with a bijection preserves fiber cardinality. The collision estimates
follow by summing the corresponding counts.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Concepts.SemidirectHSP.RelabelFibers

section Relabel

variable {α β : Type*}

/-- Reindex the fiber by pairing an admissible index with an element of its slice. -/
def fiberEquiv (π : α ≃ α) (f : α → β) (w : β) :
    {b : α // f (π b) = w} ≃ {b : α // f b = w} where
  toFun x := ⟨π x.1, x.2⟩
  invFun x := ⟨π.symm x.1, by rw [Equiv.apply_symm_apply]; exact x.2⟩
  left_inv x := by simp
  right_inv x := by simp

/-- Cardinality fiber comp bijective. -/
theorem card_fiber_comp_bijective (π : α ≃ α) (f : α → β) (w : β) :
    Nat.card {b : α // f (π b) = w} = Nat.card {b : α // f b = w} :=
  Nat.card_congr (fiberEquiv π f w)

/-- Reindex function-space fibers along the given bijection. -/
def fiberEquivPi {n : ℕ} (π : α ≃ α) (f : (Fin n → α) → β) (w : β) :
    {v : Fin n → α // f (fun i => π (v i)) = w} ≃ {v : Fin n → α // f v = w} where
  toFun x := ⟨fun i => π (x.1 i), x.2⟩
  invFun x := ⟨fun i => π.symm (x.1 i), by
    have h : (fun i => π (π.symm (x.1 i))) = x.1 := by
      funext i; exact Equiv.apply_symm_apply π (x.1 i)
    rw [h]; exact x.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    simp

/-- Cardinality fiber comp bijective pi. -/
theorem card_fiber_comp_bijective_pi {n : ℕ} (π : α ≃ α)
    (f : (Fin n → α) → β) (w : β) :
    Nat.card {v : Fin n → α // f (fun i => π (v i)) = w}
      = Nat.card {v : Fin n → α // f v = w} :=
  Nat.card_congr (fiberEquivPi π f w)

end Relabel

/-- Coll count. -/
def collCount (m L : ℕ) : ℕ :=
  (m % L) * (m / L + 1) ^ 2 + (L - m % L) * (m / L) ^ 2

/-- Coll count identity. -/
theorem collCount_eq (m L a r : ℕ) (hm : m = a * L + r) (hr : r < L) :
    collCount m L = r * (a + 1) ^ 2 + (L - r) * a ^ 2 := by
  have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le r) hr
  have h1 : m % L = r := by
    rw [hm, Nat.add_comm (a * L) r, Nat.mul_comm a L, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr]
  have h2 : m / L = a := by
    rw [hm, Nat.add_comm (a * L) r, Nat.mul_comm a L,
      Nat.add_mul_div_left r a hL0, Nat.div_eq_of_lt hr, Nat.zero_add]
  unfold collCount
  rw [h1, h2]

/-- Key identity. -/
theorem key_identity (m a r L : ℤ) (hm : m = a * L + r) :
    2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2)
      = m ^ 2 + 1 - ((L - 2) * (a ^ 2 * L + 2 * a * r) + (r - 1) ^ 2) := by
  rw [hm]; ring

/-- Key bound. -/
theorem key_bound (m a r L : ℤ) (hm : m = a * L + r) (hL : 2 ≤ L)
    (ha : 0 ≤ a) (hr : 0 ≤ r) :
    2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2) ≤ m ^ 2 + 1 := by
  rw [key_identity m a r L hm]
  have h1 : (0 : ℤ) ≤ (L - 2) * (a ^ 2 * L + 2 * a * r) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith [sq_nonneg a]
  have h2 : (0 : ℤ) ≤ (r - 1) ^ 2 := sq_nonneg _
  linarith

/-- Two multiplication coll pairs upper bound. -/
theorem two_mul_collPairs_le' (m L a r : ℕ) (hm : m = a * L + r) (hr : r < L)
    (hL : 2 ≤ L) : 2 * collCount m L ≤ m ^ 2 + 1 := by
  rw [collCount_eq m L a r hm hr]
  have hsub : (r : ℤ) ≤ (L : ℤ) := by exact_mod_cast le_of_lt hr
  have hmz : (m : ℤ) = (a : ℤ) * (L : ℤ) + (r : ℤ) := by
    rw [hm]; push_cast; ring
  have hgoal : ((2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2) : ℕ) : ℤ)
      ≤ ((m ^ 2 + 1 : ℕ) : ℤ) := by
    have hcast : ((2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2) : ℕ) : ℤ)
        = 2 * ((r : ℤ) * ((a : ℤ) + 1) ^ 2
            + ((L : ℤ) - (r : ℤ)) * (a : ℤ) ^ 2) := by
      push_cast [Nat.cast_sub (le_of_lt hr)]
      ring
    rw [hcast]
    push_cast
    have := key_bound (m : ℤ) (a : ℤ) (r : ℤ) (L : ℤ) hmz (by exact_mod_cast hL)
      (by positivity) (by positivity)
    linarith
  exact_mod_cast hgoal

/-- Two multiplication coll pairs upper bound. -/
theorem two_mul_collPairs_le (m L : ℕ) (hL : 2 ≤ L) :
    2 * collCount m L ≤ m ^ 2 + 1 :=
  two_mul_collPairs_le' m L (m / L) (m % L)
    (by rw [Nat.mul_comm]; exact (Nat.div_add_mod m L).symm)
    (Nat.mod_lt _ (by omega)) hL

/-- Collisions lt square. -/
theorem collisions_lt_sq (m L : ℕ) (hm : 2 ≤ m) (hL : 2 ≤ L) :
    collCount m L < m ^ 2 := by
  have h := two_mul_collPairs_le m L hL
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  nlinarith

/-- Coll count two even. -/
theorem collCount_two_even (a : ℕ) : collCount (2 * a) 2 = 2 * a ^ 2 := by
  rw [collCount_eq (2 * a) 2 a 0 (by ring) (by omega)]
  norm_num

/-- Coll count one. -/
theorem collCount_one (m : ℕ) : collCount m 1 = m ^ 2 := by
  rw [collCount_eq m 1 m 0 (by ring) (by omega)]
  norm_num

end Qatlib.Concepts.SemidirectHSP.RelabelFibers
