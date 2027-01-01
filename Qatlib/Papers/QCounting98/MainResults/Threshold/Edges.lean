/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Flows.GraphConnect.LowerReduct.RelationQueryBound

@[expose] public section

/-!
# Adjacent Hamming layers for the threshold decision in §4, p. 11
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Finset
open Qatlib.Concepts.GraphConnect.LowerReduct
open scoped Matrix.Norms.L2Operator

variable {N t : ℕ} {s r : Finset (Fin N)}

/-- Neighbours across the boundary between Hamming weights `t` and `t + 1`.
Keeping isolated rows makes the matrix independent of any choice of enumerations. -/
def adjacent (t : ℕ) (s : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  if s.card = t then sᶜ.image (fun i => insert i s)
  else if s.card = t + 1 then s.image s.erase
  else ∅

/-- Each edge has one endpoint obtained by adding a single absent position to the other. -/
theorem mem_adjacent :
    r ∈ adjacent t s ↔
      (s.card = t ∧ ∃ i ∉ s, insert i s = r) ∨
      (r.card = t ∧ ∃ i ∉ r, insert i r = s) := by
  constructor
  · intro h
    unfold adjacent at h
    split at h
    · exact Or.inl ⟨by assumption, by simpa only [mem_image, mem_compl] using h⟩
    split at h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact Or.inr ⟨by rw [card_erase_of_mem hi]; omega,
        i, notMem_erase i s, insert_erase hi⟩
    exact False.elim (notMem_empty _ h)
  · rintro (⟨hs, i, hi, rfl⟩ | ⟨hr, i, hi, rfl⟩)
    · rw [adjacent, ite_eq_left hs]
      exact mem_image.mpr ⟨i, mem_compl.mpr hi, rfl⟩
    rw [adjacent, card_insert_of_notMem hi, hr, ite_eq_right (by omega), ite_eq_left rfl]
    exact mem_image.mpr ⟨i, mem_insert_self _ _, erase_insert hi⟩

/-- The threshold relation is undirected. -/
theorem adjacent_symm : r ∈ adjacent t s ↔ s ∈ adjacent t r := by
  rw [mem_adjacent, mem_adjacent]
  exact or_comm

/-- Only pairs with Hamming weights on opposite sides of the boundary contribute. -/
theorem adjacent_weights (h : r ∈ adjacent t s) :
    s.card = t ∧ r.card = t + 1 ∨ s.card = t + 1 ∧ r.card = t := by
  rcases mem_adjacent.mp h with ⟨hs, i, hi, rfl⟩ | ⟨hr, i, hi, rfl⟩
  · exact Or.inl ⟨hs, by rw [card_insert_of_notMem hi, hs]⟩
  exact Or.inr ⟨by rw [card_insert_of_notMem hi, hr], hr⟩

/-- An input of weight `t` has exactly `N - t` neighbours. -/
theorem lower_degree (hs : s.card = t) : (adjacent t s).card = N - t := by
  rw [adjacent, ite_eq_left hs, card_image_iff.mpr, card_compl, Fintype.card_fin, hs]
  intro i hi j _ hij
  change insert i s = insert j s at hij
  have h : i ∈ insert j s := by rw [← hij]; exact mem_insert_self _ _
  exact (mem_insert.mp h).resolve_right (mem_compl.mp hi)

/-- An input of weight `t + 1` has exactly `t + 1` neighbours. -/
theorem upper_degree (hs : s.card = t + 1) : (adjacent t s).card = t + 1 := by
  rw [adjacent, ite_eq_right (by omega), ite_eq_left hs, card_image_iff.mpr, hs]
  intro i hi j _ hij
  by_contra hne
  have h : i ∈ s.erase j := mem_erase.mpr ⟨hne, hi⟩
  rw [← hij] at h
  exact notMem_erase i s h

end Qatlib.Papers.QCounting98.MainResults.Threshold
