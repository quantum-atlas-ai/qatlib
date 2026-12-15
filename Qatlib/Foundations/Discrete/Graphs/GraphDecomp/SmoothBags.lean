/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Mathlib.Data.Finset.Card

/-!
# Smooth exchange paths between equal-size bags

Two bags with the same size can be joined by single-vertex exchanges without
increasing the bag size. The exchange walk retains their common vertices and
uses one transition for every vertex of the target missing from the source.
This is a local refinement step. Global tree-decomposition smoothing and the
reduced bag count are separate results.
-/

@[expose] public section

namespace Qatlib.Foundations.GraphDecomp

variable {V : Type*} [DecidableEq V]

/-- A bag of width `t` with exactly `t + 1` vertices. -/
abbrev SizedBag (V : Type*) (t : ℕ) := {s : Finset V // s.card = t + 1}

/-- The simple graph on fixed-size bags, with an edge for a single exchange. -/
def smoothBagGraph (V : Type*) [DecidableEq V] (t : ℕ) : SimpleGraph (SizedBag V t) where
  Adj A B := (A.val \ B.val).card = 1 ∧ (B.val \ A.val).card = 1
  symm.symm _ _ h := ⟨h.2, h.1⟩
  loopless.irrefl A h := by
    have h' := h.1
    simp at h'

/-- Adjacent width-`t` bags have an intersection of exactly `t` vertices. -/
theorem smoothBagGraph_card_inter {t : ℕ} {A B : SizedBag V t}
    (h : (smoothBagGraph V t).Adj A B) : (A.val ∩ B.val).card = t := by
  have hc := Finset.card_sdiff_add_card_inter A.val B.val
  have hd : (A.val \ B.val).card = 1 := h.1
  rw [hd, A.property] at hc
  omega

/-- Exchange one unwanted vertex for one missing target vertex, retaining
every vertex common to the source and target. -/
theorem exists_smoothBag_exchange {t : ℕ} (A B : SizedBag V t)
    (h : 0 < (B.val \ A.val).card) :
    ∃ C : SizedBag V t, (smoothBagGraph V t).Adj A C ∧
      (B.val \ C.val).card + 1 = (B.val \ A.val).card ∧ A.val ∩ B.val ⊆ C.val := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h
  have heq : (A.val \ B.val).card = (B.val \ A.val).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (A.property.trans B.property.symm)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (heq ▸ h : 0 < (A.val \ B.val).card)
  obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hxA, hxB⟩ := Finset.mem_sdiff.mp hx
  let s := insert y (A.val.erase x)
  have hs : s.card = t + 1 := by
    change (insert y (A.val.erase x)).card = _
    rw [Finset.card_insert_of_notMem (fun hm => hyA (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_add_one hxA, A.property]
  have hleft : A.val \ s = {x} := by
    apply Finset.ext
    intro z
    simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    grind
  have hright : s \ A.val = {y} := by
    apply Finset.ext
    intro z
    simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    grind
  have htarget : B.val \ s = (B.val \ A.val).erase y := by
    apply Finset.ext
    intro z
    simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    grind
  refine ⟨⟨s, hs⟩, ?_, ?_, ?_⟩
  · change (A.val \ s).card = 1 ∧ (s \ A.val).card = 1
    simp [hleft, hright]
  · change (B.val \ s).card + 1 = _
    rw [htarget, Finset.card_erase_add_one hy]
  · intro z hz
    have hz' := Finset.mem_inter.mp hz
    have hne : z ≠ x := fun he => hxB (he ▸ hz'.2)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hz'.1⟩)

/-- Equal-size bags are joined by a smooth exchange walk of exact length, keeping their
intersection in every visited bag. -/
theorem exists_smoothBag_walk {t : ℕ} (A B : SizedBag V t) :
    ∃ w : (smoothBagGraph V t).Walk A B,
      w.length = (B.val \ A.val).card ∧
        ∀ i ≤ w.length, A.val ∩ B.val ⊆ (w.getVert i).val := by
  by_cases hz : (B.val \ A.val).card = 0
  · have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz)
    have hBA : B = A := Subtype.ext (Finset.eq_of_subset_of_card_le hsub
      (A.property.trans B.property.symm).le)
    subst B
    refine ⟨.nil, by simp, ?_⟩
    intro i _
    exact Finset.inter_subset_left
  · obtain ⟨C, hAC, hcard, hkeep⟩ := exists_smoothBag_exchange A B (Nat.pos_of_ne_zero hz)
    obtain ⟨tail, hlen, htail⟩ := exists_smoothBag_walk C B
    refine ⟨.cons hAC tail, ?_, ?_⟩
    · simpa [SimpleGraph.Walk.length_cons, hlen] using hcard
    · intro i hi
      cases i with
      | zero => exact Finset.inter_subset_left
      | succ i =>
        have hi' : i ≤ tail.length := by simpa using hi
        have hsub : A.val ∩ B.val ⊆ C.val ∩ B.val :=
          Finset.subset_inter hkeep Finset.inter_subset_right
        exact hsub.trans (htail i hi')
termination_by (B.val \ A.val).card
decreasing_by omega

end Qatlib.Foundations.GraphDecomp
