/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Available local filters that can touch a forced perturbation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

open Finset

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}

/-- Label i can influence any label in the finite set a i. The root
may be an observable with many more neighbors than a single filter. -/
def neighbors (a : ι → Finset ι) (P : Finset ι) := P.biUnion a

/-- Available updates in the neighborhood of at least one forced label. -/
def active (a : ι → Finset ι) (P D : Finset ι) := D ∩ neighbors a P

theorem mem_neighbors : i ∈ neighbors a P ↔ ∃ j ∈ P, i ∈ a j :=
  mem_biUnion

theorem active_mono (h : E ⊆ D) : active a P E ⊆ active a P D :=
  inter_subset_inter h (Subset.refl _)

theorem active_single (a : ι → Finset ι) (D : Finset ι) (i : ι) :
    active a {i} D ⊆ a i := by
  intro j hj
  simpa [neighbors] using (mem_inter.mp hj).2

theorem active_size (hi : i ∈ active a P D) :
    (active a P (D.erase i)).card + 1 = (active a P D).card := by
  have he : active a P (D.erase i) = (active a P D).erase i := by
    ext j
    simp only [active,mem_inter,mem_erase,and_assoc]
  rw [he]
  exact card_erase_add_one hi

theorem active_insert (a : ι → Finset ι) (P D : Finset ι) (i : ι) :
    (active a (insert i P) D).card ≤ (active a P D).card + (a i).card := by
  have h : active a (insert i P) D ⊆ active a P D ∪ a i := by
    intro j hj
    obtain ⟨hd,hn⟩ := mem_inter.mp hj
    obtain ⟨k,hk,hz⟩ := mem_neighbors.mp hn
    rcases mem_insert.mp hk with rfl | hs
    · exact mem_union.mpr (.inr hz)
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hd,mem_neighbors.mpr ⟨k,hs,hz⟩⟩))
  exact (card_le_card h).trans (card_union_le _ _)

/-- All paths of at most d further updates from the indicated labels
avoid the deleted set B. The starting labels themselves are not tested. -/
def Away (a : ι → Finset ι) (B : Finset ι) : ℕ → Finset ι → Prop
  | 0, _ => True
  | l+1, P => ∀ i ∈ neighbors a P, i ∉ B ∧ Away a B l (insert i P)

theorem Away.subset (h : Away a B d P) (hs : Q ⊆ P) : Away a B d Q := by
  induction d generalizing P Q with
  | zero => trivial
  | succ d ih =>
    intro i hi
    obtain ⟨j,hj,hh⟩ := mem_neighbors.mp hi
    obtain ⟨hv,hr⟩ := h i (mem_neighbors.mpr ⟨j,hs hj,hh⟩)
    exact ⟨hv,ih hr (insert_subset_insert i hs)⟩

theorem Away.next (h : Away a B (d+1) P) (hi : i ∈ active a P D) :
    i ∉ B ∧ Away a B d (insert i P) ∧ Away a B d {i} := by
  obtain ⟨hf,he⟩ := h i (mem_inter.mp hi).2
  exact ⟨hf,he,he.subset (singleton_subset_iff.mpr (mem_insert_self _ _))⟩

end Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
