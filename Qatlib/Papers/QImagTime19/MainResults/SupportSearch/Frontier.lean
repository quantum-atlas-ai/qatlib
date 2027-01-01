/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportResponse.Truncate
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Frontier of the finite search for connected support labels
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSearch

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (neighbors mem_neighbors)
open Qatlib.Papers.QImagTime19.MainResults.SupportResponse (Attached)

variable {J : Type} [DecidableEq J] {C D S B : Finset J}
  {start : Finset J} {links : J → Finset J} {i : J} {h b k : ℕ}

/-- Neighbors of the chosen labels C and the initial region, omitting
both the accepted and the explicitly excluded labels D. -/
def front (start : Finset J) (links : J → Finset J) (C D : Finset J) :=
  (start ∪ neighbors links C) \ (C ∪ D)

theorem complete (ha : Attached start links S) (hc : C ⊆ S) (hd : Disjoint S D)
    (he : front start links C D = ∅) : C = S := by
  apply Subset.antisymm hc
  apply ha C hc
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  by_contra h
  have hm : j ∈ front start links C D :=
    mem_sdiff.mpr ⟨hj',fun e => h ((mem_union.mp e).resolve_right (disjoint_left.mp hd hj))⟩
  exact notMem_empty _ (he ▸ hm)

/-- At most this many labels could be encountered on the path to S. -/
def remaining (start : Finset J) (links : J → Finset J) (S C D : Finset J) :=
  (start ∪ neighbors links S) \ (C ∪ D)

theorem visit (hc : C ⊆ S) :
    front start links C D ⊆ remaining start links S C D := by
  intro j hj
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hj
  refine mem_sdiff.mpr ⟨?_,hy⟩
  rcases mem_union.mp hx with h|h
  · exact mem_union_left _ h
  obtain ⟨i,hi,hj⟩ := mem_neighbors.mp h
  exact mem_union_right _ (mem_neighbors.mpr ⟨i,hc hi,hj⟩)

theorem take (hi : i ∈ remaining start links S C D) :
    (remaining start links S (insert i C) D).card < (remaining start links S C D).card := by
  have he : remaining start links S (insert i C) D = (remaining start links S C D).erase i := by
    ext
    simp only [remaining,mem_sdiff,mem_union,mem_insert,mem_erase]
    tauto
  rw [he]
  exact card_erase_lt_of_mem hi

theorem skip (hi : i ∈ remaining start links S C D) :
    (remaining start links S C (insert i D)).card < (remaining start links S C D).card := by
  have he : remaining start links S C (insert i D) = (remaining start links S C D).erase i := by
    ext
    simp only [remaining,mem_sdiff,mem_union,mem_insert,mem_erase]
    tauto
  rw [he]
  exact card_erase_lt_of_mem hi

end Qatlib.Papers.QImagTime19.MainResults.SupportSearch
