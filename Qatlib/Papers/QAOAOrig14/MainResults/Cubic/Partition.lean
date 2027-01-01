/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Shapes

@[expose] public section

/-!
# Covering all triangles by disjoint supports

An isolated triangle is closed by definition. In a crossed square
both endpoints of its diagonal have used all three of their edges.
This forces the same closure even if the two tips are adjacent.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {s t : Finset V} {a b c d : V}

/-- Every triangle lies in one of the supports from Eq. (31)
or the complete four-vertex exception. -/
theorem piece_of_triangle (h : tri G a b c) :
    ∃ s, piece G s ∧ {a,b,c} ⊆ s := by
  by_cases hs : sealed G {a,b,c}
  · exact ⟨_,Or.inl ⟨_,_,_,h,rfl,hs⟩,Finset.Subset.rfl⟩
  unfold sealed at hs
  push Not at hs
  obtain ⟨u,hu,v,hv,w,ht,hw⟩ := hs
  have he : (({a,b,c} : Finset V).erase u).erase v |>.Nonempty := by
    rw [← Finset.card_pos]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht.1.ne.symm,hv⟩),
      Finset.card_erase_of_mem hu,h.card]
    decide
  obtain ⟨z,hz⟩ := he
  obtain ⟨hvz,hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨huz,hz⟩ := Finset.mem_erase.mp hz
  have hg : tri G u v z := ⟨ht.1,h.complete _ hu _ hz huz.symm,h.complete _ hv _ hz hvz.symm⟩
  have hsub : ({u,v,z} : Finset V) = {a,b,c} := by
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hu,hv,hz⟩
    · rw [h.card,hg.card]
  refine ⟨{u,v,z,w},Or.inr ⟨u,v,z,w,hg,ht,fun h => hw (h ▸ hz),rfl⟩,?_⟩
  rw [← hsub]
  simp [Finset.insert_subset_iff]

/-- Each piece has a vertex whose incident internal edges are all
in triangles and reach every other site of that piece. -/
theorem piece.hub (hs : piece G s) :
    ∃ a ∈ s, (∃ b ∈ s, ∃ c, tri G a b c) ∧
      ∀ x ∈ s, x = a ∨ ∃ y, tri G a x y := by
  rcases hs with ⟨a,b,c,h,rfl,_⟩|⟨a,b,c,d,h,g,_,rfl⟩
  · refine ⟨a,by simp,⟨b,by simp,c,h⟩,?_⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨_,h⟩
    · exact Or.inr ⟨b,h.2.1,h.1,h.2.2.symm⟩
  · refine ⟨a,by simp,⟨b,by simp,c,h⟩,?_⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨_,h⟩
    · exact Or.inr ⟨b,h.2.1,h.1,h.2.2.symm⟩
    · exact Or.inr ⟨b,g.2.1,h.1,g.2.2.symm⟩

variable [G.LocallyFinite] (hd : G.IsRegularOfDegree 3)
include hd

/-- All common neighbors of an internal edge stay in the given piece. -/
theorem piece.closed (hs : piece G s) : sealed G s := by
  rcases hs with ⟨_,_,_,_,_,hs⟩|⟨a,b,c,d,h,g,hne,rfl⟩
  · exact hs
  intro x hx y hy z ht
  have ha (u : V) (hu : G.Adj a u) : u ∈ ({a,b,c,d} : Finset V) := by
    have hm := (G.mem_neighborFinset a u).mpr hu
    rw [saturated hd h.1 h.2.1 g.2.1 h.2.2.ne g.2.2.ne hne] at hm
    exact Finset.mem_insert_of_mem hm
  have hb (u : V) (hu : G.Adj b u) : u ∈ ({a,b,c,d} : Finset V) := by
    have hm := (G.mem_neighborFinset b u).mpr hu
    rw [saturated hd h.1.symm h.2.2 g.2.2 h.2.1.ne g.2.1.ne hne] at hm
    simp only [Finset.mem_insert] at hm ⊢
    exact hm.imp_right Or.inr
  have hc (he : G.Adj c d) (hu : G.Adj c z) : z ∈ ({a,b,c,d} : Finset V) := by
    have hm := (G.mem_neighborFinset c z).mpr hu
    rw [saturated hd h.2.1.symm h.2.2.symm he h.1.ne g.2.1.ne g.2.2.ne] at hm
    simp only [Finset.mem_insert] at hm ⊢
    exact hm.imp_right (Or.imp_right Or.inr)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl
  · exact ha _ ht.2.1
  · exact hb _ ht.2.1
  · rcases hy with rfl|rfl|rfl|rfl
    · exact ha _ ht.2.2
    · exact hb _ ht.2.2
    · exact (ht.1.ne rfl).elim
    · exact hc ht.1 ht.2.1
  · rcases hy with rfl|rfl|rfl|rfl
    · exact ha _ ht.2.2
    · exact hb _ ht.2.2
    · exact hc ht.1.symm ht.2.2
    · exact (ht.1.ne rfl).elim

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
