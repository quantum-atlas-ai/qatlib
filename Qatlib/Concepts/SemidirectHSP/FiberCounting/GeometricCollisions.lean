/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Tactic

/-!
# Collision counts for geometric sums

Partitions ordered collisions by the fibers of a finite geometric sum and uses
the closed count to bound the number of pairs.
-/

@[expose] public section

namespace Qatlib.Concepts.SemidirectHSP.GeometricCollisions

open Finset

/-- G. -/
def G (ν : ℤ) (c : ℕ) : ℤ := ∑ j ∈ Finset.range c, ν ^ j

/-- G the successor index. -/
lemma G_succ (ν : ℤ) (n : ℕ) : G ν (n + 1) = G ν n + ν ^ n := by
  simp [G, Finset.sum_range_succ]

/-- G addition. -/
lemma G_add (ν : ℤ) (a k : ℕ) : G ν (a + k) = G ν a + ν ^ a * G ν k := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
      have h1 : a + (k + 1) = a + k + 1 := by omega
      rw [h1, G_succ, ih, G_succ, pow_add]
      ring

/-- G subtraction. -/
theorem G_sub (ν : ℤ) {c c' : ℕ} (h : c' ≤ c) :
    G ν c - G ν c' = ν ^ c' * G ν (c - c') := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [G_add, Nat.add_sub_cancel_left]
  ring

/-- Fib. -/
def fib (m L j : ℕ) : Finset ℕ := (Finset.range m).filter (fun b => b % L = j)

/-- Coll pairs. -/
def collPairs (m L : ℕ) : ℕ :=
  ((Finset.range m).product (Finset.range m)).filter
    (fun p : ℕ × ℕ => p.1 % L = p.2 % L) |>.card

/-- Coll pairs identity sum fib. -/
theorem collPairs_eq_sum_fib (m L : ℕ) :
    collPairs m L = ∑ b ∈ Finset.range m, (fib m L (b % L)).card := by
  rw [collPairs, Finset.card_filter]
  rw [show (Finset.range m).product (Finset.range m) = (Finset.range m) ×ˢ (Finset.range m)
      from rfl, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [fib, Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro b' _
  by_cases h : b % L = b' % L
  · simp [h]
  · simp [h, Ne.symm h]

/-- Fib cardinality. -/
theorem fib_card (m L j : ℕ) (hL : 0 < L) (hj : j < L) :
    (fib m L j).card = m / L + (if j < m % L then 1 else 0) := by
  have h1 : fib m L j = (Finset.range m).filter (fun b => b ≡ j [MOD L]) := by
    rw [fib]
    apply Finset.filter_congr
    intro b _
    constructor
    · intro h; rw [Nat.ModEq, h, Nat.mod_eq_of_lt hj]
    · intro h
      rw [Nat.ModEq] at h
      rwa [Nat.mod_eq_of_lt hj] at h
  rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card m hL j,
    Nat.mod_eq_of_lt hj]

/-- Count lt mod. -/
theorem count_lt_mod (m L r : ℕ) (hL : 0 < L) (hr : r ≤ m % L) :
    ((Finset.range m).filter (fun b => b % L < r)).card = r * (m / L + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr' : r ≤ m % L := le_trans (Nat.le_succ r) hr
      have ih' := ih hr'
      have hset : (Finset.range m).filter (fun b => b % L < r + 1)
          = (Finset.range m).filter (fun b => b % L < r)
            ∪ (Finset.range m).filter (fun b => b % L = r) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, h⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by omega⟩
          · exact ⟨h1, by omega⟩
      have hdisj : Disjoint ((Finset.range m).filter (fun b => b % L < r))
          ((Finset.range m).filter (fun b => b % L = r)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        simp only [Finset.mem_filter] at hb1 hb2
        omega
      have hrL : r < L := by have := Nat.mod_lt m hL; omega
      have hclass : ((Finset.range m).filter (fun b => b % L = r)).card = m / L + 1 := by
        have h2 : r < m % L := by omega
        rw [← fib, fib_card m L r hL hrL]
        simp [h2]
      rw [hset, Finset.card_union_of_disjoint hdisj, ih', hclass]
      ring

/-- Coll pairs closed. -/
theorem collPairs_closed (m L a r : ℕ) (hL : 0 < L) (hr : r < L) (hm : m = a * L + r) :
    collPairs m L = r * (a + 1) ^ 2 + (L - r) * a ^ 2 := by
  have hdiv : m / L = a := by
    rw [hm, Nat.mul_comm a L, Nat.mul_add_div hL, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : m % L = r := by
    rw [hm, Nat.mul_comm a L, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have h1 : collPairs m L = ∑ b ∈ Finset.range m, (m / L + (if b % L < m % L then 1 else 0)) := by
    rw [collPairs_eq_sum_fib]
    refine Finset.sum_congr rfl ?_
    intro b _
    exact fib_card m L (b % L) hL (Nat.mod_lt b hL)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.card_filter (fun x => x % L < m % L) (Finset.range m)]
  rw [count_lt_mod m L (m % L) hL le_rfl, hdiv, hmod]
  have hLr : r ≤ L := le_of_lt hr
  nlinarith [Nat.sub_add_cancel hLr]

/-- Coll pairs divisibility. -/
theorem collPairs_dvd (m L a : ℕ) (hL : 0 < L) (hm : m = a * L) :
    L * collPairs m L = m * m := by
  have h := collPairs_closed m L a 0 hL (by omega) (by rw [hm]; ring)
  have h2 : collPairs m L = L * a ^ 2 := by rw [h]; simp
  rw [h2, hm]
  ring

/-- Two multiplication coll pairs upper bound. -/
theorem two_mul_collPairs_le (m L a r : ℕ) (hL : 2 ≤ L) (hr : r < L) (hm : m = a * L + r) :
    2 * collPairs m L ≤ m ^ 2 + 1 := by
  rw [collPairs_closed m L a r (by omega) hr hm]
  have hLr : r ≤ L := le_of_lt hr

  have key : ((L : ℤ) - 2) * ((a : ℤ) ^ 2 * L + 2 * a * r) + ((r : ℤ) - 1) ^ 2
      = ((a * L + r : ℕ) : ℤ) ^ 2 + 1
        - 2 * ((r * (a + 1) ^ 2 + (L - r) * a ^ 2 : ℕ) : ℤ) := by
    have hcast : ((L - r : ℕ) : ℤ) = (L : ℤ) - r := by
      rw [Nat.cast_sub hLr]
    push_cast [hcast]
    ring
  have h1 : (0 : ℤ) ≤ ((L : ℤ) - 2) * ((a : ℤ) ^ 2 * L + 2 * a * r) := by
    have h2 : (2 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    have h3 : (0 : ℤ) ≤ (a : ℤ) ^ 2 * L + 2 * a * r := by positivity
    nlinarith
  have h2 : (0 : ℤ) ≤ ((r : ℤ) - 1) ^ 2 := sq_nonneg _
  have h3 : (0 : ℤ) ≤ ((a * L + r : ℕ) : ℤ) ^ 2 + 1
      - 2 * ((r * (a + 1) ^ 2 + (L - r) * a ^ 2 : ℕ) : ℤ) := by
    rw [← key]; linarith
  have h4 : (2 : ℤ) * ((r * (a + 1) ^ 2 + (L - r) * a ^ 2 : ℕ) : ℤ)
      ≤ ((a * L + r : ℕ) : ℤ) ^ 2 + 1 := by linarith
  have := h4
  rw [← hm] at this
  exact_mod_cast this

/-- Two multiplication upper bound of closed. -/
theorem two_mul_le_of_closed (m L a r : ℕ) (hL : 2 ≤ L) (hr : r < L) (hm : m = a * L + r) :
    2 * (r * (a + 1) ^ 2 + (L - r) * a ^ 2) ≤ m ^ 2 + 1 := by
  have h := two_mul_collPairs_le m L a r hL hr hm
  rwa [collPairs_closed m L a r (by omega) hr hm] at h

end Qatlib.Concepts.SemidirectHSP.GeometricCollisions
