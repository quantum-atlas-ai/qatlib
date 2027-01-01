/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.TreeChannel
public import Qatlib.Papers.RiemannQITE25.MainResults.ForwardCost

@[expose] public section

/-!
# The input to the last writer of a stored conjunction tree

Every previously written bit is a conjunction on a proper subset
of the control labels. This discharges the last-writer assumption
directly from the same code used for joint erasure.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TreePrefix

open FlagTree TreeChannel WireSeparation FlagAddress

variable {W : Type} [DecidableEq W] {T : FlagTree.Tree W}

private theorem proper {L R : Finset W} (h : Disjoint L R) (hr : R.Nonempty)
    {S : Finset W} (hs : S ⊆ L) : S ≠ L ∪ R := by
  obtain ⟨i,hi⟩ := hr
  intro he
  rw [he] at hs
  exact Finset.disjoint_left.mp h (hs (Finset.mem_union_right _ hi)) hi

/-- Each stored wire is a conjunction of leaves. Only the root tests
all leaves simultaneously. -/
theorem supports (hv : Valid T) {i : W} (hi : i ∈ wires T) :
    ∃ S : Finset W, S ⊆ leaves T ∧ (S = leaves T → i = root T) ∧
      ∀ A, i ∈ code T A ↔ S ⊆ A := by
  induction T with
  | leaf w =>
    simp [wires] at hi
    subst i
    refine ⟨{w},Finset.Subset.refl _,fun _ => rfl,?_⟩
    intro A
    by_cases ha : w ∈ A <;> simp [code,ha]
  | join w l r il ir =>
    obtain ⟨hl,hr,hd,hw,hw'⟩ := hv
    have hg := hd.mono (leaf_subset l) (leaf_subset r)
    rw [wires,Finset.mem_insert,Finset.mem_union] at hi
    rw [leaves]
    rcases hi with rfl|h|h
    · refine ⟨_,Finset.Subset.refl _,fun _ => rfl,?_⟩
      intro A
      have hn : i ∉ code l A := fun e => hw (code_subset _ _ e)
      have hn' : i ∉ code r A := fun e => hw' (code_subset _ _ e)
      by_cases hu : leaves l ∪ leaves r ⊆ A <;> simp [code,hu,hn,hn']
    · obtain ⟨S,hs,_,hc⟩ := il hl h
      refine ⟨S,hs.trans Finset.subset_union_left,
        fun e => (proper hg (has_leaf r) hs e).elim,?_⟩
      intro A
      have hn : i ≠ w := fun e => hw (e ▸ h)
      have hm : i ∉ code r A := fun e => Finset.disjoint_left.mp hd h (code_subset r A e)
      by_cases hu : leaves l ∪ leaves r ⊆ A <;> simp [code,hu,hn,hm,hc]
    · obtain ⟨S,hs,_,hc⟩ := ir hr h
      refine ⟨S,hs.trans Finset.subset_union_right,?_,?_⟩
      · intro e
        rw [Finset.union_comm] at e
        exact (proper hg.symm (has_leaf l) hs e).elim
      intro A
      have hn : i ≠ w := fun e => hw' (e ▸ h)
      have hm : i ∉ code l A := fun e => Finset.disjoint_left.mp hd (code_subset l A e) h
      by_cases hu : leaves l ∪ leaves r ⊆ A <;> simp [code,hu,hn,hm,hc]

/-- Number the data sites without using any of the flag wires. -/
def index (T : FlagTree.Tree W) : Fin (leaves T).card ↪ W :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (leaves T))).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

/-- This indexing reaches all and only the data. -/
theorem all_indices (T : FlagTree.Tree W) :
    Finset.univ.map (index T) = leaves T := by
  ext i
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (leaves T))).symm
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (e j).property
  · intro hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    exact ⟨j,Finset.mem_univ _,congrArg Subtype.val hj⟩

/-- Turn an input subset of the numbered controls into a logical address. -/
def address (T : FlagTree.Tree W) (A : Finset (Fin (leaves T).card)) : Address T :=
  ⟨A.map (index T),Finset.mem_powerset.mpr (by
    exact (Finset.map_subset_map.mpr (Finset.subset_univ _)).trans (all_indices T).subset)⟩

private theorem reflect (T : FlagTree.Tree W) {S : Finset W} (hs : S ⊆ leaves T) :
    ∃ P, (address T P).val = S := by
  refine ⟨Finset.univ.filter (fun i => index T i ∈ S),?_⟩
  ext i
  rw [address,Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    have hu := hs hi
    rw [← all_indices T] at hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hu
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,hi⟩,rfl⟩

/-- The last writer sees all stored labels except for its own clean zero bit. -/
def before (T : FlagTree.Tree W) (A : Finset (Fin (leaves T).card)) : Bits W :=
  fun i => if i = root T then false else stored T (address T A) i

/-- All previous results and the unused zero bits are valid proper-subset labels. -/
theorem labels (hv : Valid T) : Labels (before T) := by
  have hn : (∅ : Finset (Fin (leaves T).card)) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    simp [ne_of_gt (Finset.card_pos.mpr (has_leaf T)) |>.symm] at this
  intro i
  by_cases he : i = root T
  · exact ⟨∅,hn,fun A => by simp [before,he]⟩
  by_cases hi : i ∈ wires T
  · obtain ⟨S,hs,hn',hc⟩ := supports hv hi
    obtain ⟨P,hp⟩ := reflect T hs
    change P.map (index T) = S at hp
    refine ⟨P,?_,?_⟩
    · intro eq
      rw [eq,all_indices] at hp
      exact he (hn' hp.symm)
    intro A
    simp [before,he,stored,hc,address,← hp]
  · have hx (A) : i ∉ code T A := fun h => hi (code_subset _ _ h)
    exact ⟨∅,hn,fun A => by simp [before,he,stored,hx]⟩

end Qatlib.Papers.RiemannQITE25.MainResults.TreePrefix
