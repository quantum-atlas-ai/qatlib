/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Partition

@[expose] public section

/-!
# Distinct triangle configurations are vertex-disjoint

Any two triangles meeting at a cubic vertex must share a second
vertex. Closure then propagates membership through each support.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {s t : Finset V} {a b c : V}

section
variable [G.LocallyFinite] (hd : G.IsRegularOfDegree 3)
include hd

/-- Every vertex of a piece belongs to an internal triangle. -/
theorem piece.thick (hs : piece G s) (ha : a ∈ s) :
    ∃ b ∈ s, ∃ c ∈ s, tri G a b c := by
  obtain ⟨x,hx,⟨y,hy,z,h⟩,hlink⟩ := hs.hub
  rcases hlink a ha with rfl|⟨d,hg⟩
  · exact ⟨y,hy,z,hs.closed hd _ ha _ hy _ h,h⟩
  · exact ⟨x,hx,d,hs.closed hd _ hx _ ha _ hg,hg.1.symm,hg.2.2,hg.2.1⟩

/-- If one site of any triangle belongs to a piece then all do. -/
theorem piece.absorb (hs : piece G s) (ha : a ∈ s) (h : tri G a b c) : b ∈ s ∧ c ∈ s := by
  by_cases hb : b ∈ s
  · exact ⟨hb,hs.closed hd _ ha _ hb _ h⟩
  have hc : c ∉ s := fun hc => hb (hs.closed hd a ha c hc b ⟨h.2.1,h.1,h.2.2.symm⟩)
  obtain ⟨x,hx,y,hy,g⟩ := hs.thick hd ha
  have hm := (G.mem_neighborFinset _ _).mpr h.2.1
  rw [saturated hd g.1 g.2.1 h.1 g.2.2.ne (fun he => hb (he ▸ hx)) (fun he => hb (he ▸ hy))] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  exact False.elim (hm.elim (fun he => hc (he.symm ▸ hx))
    (fun h' => h'.elim (fun he => hc (he.symm ▸ hy)) h.2.2.ne.symm))

private theorem overlap (hs : piece G s) (ht : piece G t) (ha : a ∈ s) (hb : a ∈ t) :
    s ⊆ t := by
  obtain ⟨x,hx,_,hl⟩ := hs.hub
  have hx' : x ∈ t := by
    rcases hl a ha with rfl|⟨y,h⟩
    · exact hb
    · exact (ht.absorb hd hb (b := x) (c := y) ⟨h.1.symm,h.2.2,h.2.1⟩).1
  intro b h
  rcases hl b h with rfl|⟨y,he⟩
  · exact hx'
  · exact (ht.absorb hd hx' he).1

/-- The configurations counted on page 8 are disjoint as vertex sets. -/
theorem piece.disjoint (hs : piece G s) (ht : piece G t) (hne : s ≠ t) : Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne (Finset.Subset.antisymm (overlap hd hs ht hx hy) (overlap hd ht hs hy hx))

end

variable (G) [Fintype V]

/-- All supports, with each finite vertex set counted once. -/
def pieces := Finset.univ.filter (piece G)

/-- Number T of isolated triangles in Section V. -/
def T := ((pieces G).filter fun s => s.card = 3).card

/-- Number S of crossed squares with nonadjacent tips. -/
def S := ((pieces G).filter fun s => s.card = 4 ∧ ¬complete G s).card

/-- Number of complete four-vertex components, kept separate from S. -/
def K := ((pieces G).filter fun s => s.card = 4 ∧ complete G s).card

/-- Membership in the enumeration has precisely the geometric definition. -/
theorem mem_pieces : s ∈ pieces G ↔ piece G s := by simp [pieces]

/-- Distinct vertex sets in the enumeration are disjoint. -/
theorem pieces_disjoint [G.LocallyFinite] (hd : G.IsRegularOfDegree 3) :
    (↑(pieces G) : Set (Finset V)).PairwiseDisjoint id := by
  intro a ha b hb h
  exact ((mem_pieces G).mp ha).disjoint hd ((mem_pieces G).mp hb) h

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
