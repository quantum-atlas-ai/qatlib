/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSearch.Tree

@[expose] public section

/-!
# A bounded family containing every short connected support
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSearch

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (neighbors mem_neighbors)
open Qatlib.Papers.QImagTime19.MainResults.SupportResponse (Attached)

variable {J : Type} [LinearOrder J] {C D S B : Finset J}
  {start : Finset J} {links : J → Finset J} {i : J} {h b k : ℕ}

/-- The final filter keeps membership queries and arithmetic restricted
to small supports even in an exhausted branch. -/
def candidates (start : Finset J) (links : J → Finset J) (b h : ℕ) :=
  (search start links b ∅ ∅).filter fun S => S.card ≤ h

theorem number (start : Finset J) (links : J → Finset J) (b h : ℕ) :
    (candidates start links b h).card ≤ 2^b :=
  (card_filter_le _ _).trans (count _ _ _ _ _)

theorem size (hs : S ∈ candidates start links b h) : S.card ≤ h := (mem_filter.mp hs).2

/-- An upper bound for the number of labels encountered, including
ones explicitly rejected along the selected branch. -/
theorem required (hs : S.card ≤ h) (hl : ∀ j, (links j).card ≤ k) :
    (remaining start links S ∅ ∅).card ≤ start.card + h*k := by
  simp only [remaining,union_empty,sdiff_empty]
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ j ∈ S, (links j).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, k := sum_le_sum fun _ _ => hl _
    _ = S.card*k := by simp
    _ ≤ h*k := Nat.mul_le_mul_right _ hs

theorem covers (hb : start.card + h*k ≤ b) (hl : ∀ j, (links j).card ≤ k)
    (ha : Attached start links S) (hs : S.card ≤ h) :
    S ∈ candidates start links b h :=
  mem_filter.mpr ⟨found ha (empty_subset _) (disjoint_empty_right _) ((required hs hl).trans hb),hs⟩

end Qatlib.Papers.QImagTime19.MainResults.SupportSearch
