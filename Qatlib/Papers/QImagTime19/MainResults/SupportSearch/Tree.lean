/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSearch.Frontier
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# A bounded binary search with one decision per encountered physical term
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSearch

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (neighbors mem_neighbors)
open Qatlib.Papers.QImagTime19.MainResults.SupportResponse (Attached)

variable {J : Type} [LinearOrder J] {C D S B : Finset J}
  {start : Finset J} {links : J → Finset J} {i : J} {h b k : ℕ}

/-- Search in the specified order on the physical labels. A branch can
end early if it exhausts the available frontier. -/
def search (start : Finset J) (links : J → Finset J) :
    ℕ → Finset J → Finset J → Finset (Finset J)
  | 0,C,_ => {C}
  | b+1,C,D =>
    if h : (front start links C D).Nonempty then
      let i := (front start links C D).min' h
      search start links b (insert i C) D ∪ search start links b C (insert i D)
    else {C}

theorem count (start : Finset J) (links : J → Finset J) (b : ℕ) (C D : Finset J) :
    (search start links b C D).card ≤ 2^b := by
  induction b generalizing C D with
  | zero => simp [search]
  | succ b ih =>
    rw [search]
    split
    · exact (card_union_le _ _).trans ((Nat.add_le_add (ih _ _) (ih _ _)).trans_eq
        (by rw [pow_succ,Nat.mul_two]))
    · rw [card_singleton]
      exact Nat.one_le_pow _ _ (by decide)

/-- The successful branch tests only labels in the starting set or
touching one of the required physical terms. -/
theorem found (ha : Attached start links S) (hc : C ⊆ S) (hd : Disjoint S D)
    (hb : (remaining start links S C D).card ≤ b) :
    S ∈ search start links b C D := by
  induction b generalizing C D with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_card (visit hc)).trans hb))
    rw [search,complete ha hc hd he]
    exact mem_singleton_self _
  | succ b ih =>
    rw [search]
    split
    next h =>
      let i := (front start links C D).min' h
      have hi : i ∈ remaining start links S C D := visit hc (min'_mem _ h)
      by_cases hs : i ∈ S
      · exact mem_union_left _ (ih (insert_subset hs hc) hd
          (Nat.le_of_lt_succ ((take hi).trans_le hb)))
      · exact mem_union_right _ (ih hc (disjoint_insert_right.mpr ⟨hs,hd⟩)
          (Nat.le_of_lt_succ ((skip hi).trans_le hb)))
    next h =>
      rw [complete ha hc hd (not_nonempty_iff_eq_empty.mp h)]
      exact mem_singleton_self _

end Qatlib.Papers.QImagTime19.MainResults.SupportSearch
