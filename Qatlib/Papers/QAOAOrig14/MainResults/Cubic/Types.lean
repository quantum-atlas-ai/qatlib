/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Internal

@[expose] public section

/-!
# Common-neighbor counts for the internal edges

The diagonal of a crossed square has two common neighbors. Its
four sides have one each, unless the tips are connected and all
six edges have two. An isolated triangle has three edges of type g5.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {a b c d : V}

/-- A side of an isolated triangle has a unique common neighbor. -/
theorem isolated_count (h : tri G a b c) (hs : sealed G {a,b,c}) :
    commonCount G s(a,b) = 1 := by
  have he : G.neighborFinset a ∩ G.neighborFinset b = {c} := by
    ext z
    rw [Finset.mem_inter,mem_neighborFinset,mem_neighborFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨ha,hb⟩
      have hm := hs a (by simp) b (by simp) z ⟨h.1,ha,hb⟩
      simpa [ha.ne.symm,hb.ne.symm] using hm
    · rintro rfl
      exact h.2
  rw [commonCount_mk,he,Finset.card_singleton]

variable (hd : G.IsRegularOfDegree 3)
include hd

/-- Any edge shared by two different triangles has exactly two
common neighbors. -/
theorem shared_count (h : tri G a b c) (g : tri G a b d) (hn : c ≠ d) :
    commonCount G s(a,b) = 2 := by
  refine le_antisymm (commonCount_le_two hd h.1) ?_
  have hs : ({c,d} : Finset V) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    simp [Finset.insert_subset_iff,h.2.1,h.2.2,g.2.1,g.2.2]
  exact (Finset.card_pair hn).symm.le.trans (Finset.card_le_card hs)

/-- A side of a pair of triangles has one or two common
neighbors according to the adjacency of the tips. -/
theorem side_count (h : tri G a b c) (g : tri G a b d) (hn : c ≠ d) :
    commonCount G s(a,c) = if G.Adj c d then 2 else 1 := by
  split
  · rename_i he
    exact shared_count hd ⟨h.2.1,h.1,h.2.2.symm⟩ ⟨h.2.1,g.2.1,he⟩ g.2.2.ne
  · rename_i he
    have hi : G.neighborFinset a ∩ G.neighborFinset c = {b} := by
      rw [saturated hd h.1 h.2.1 g.2.1 h.2.2.ne g.2.2.ne hn]
      ext z
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,mem_neighborFinset]
      constructor
      · rintro ⟨rfl|rfl|rfl,hz⟩
        · exact rfl
        · exact (hz.ne rfl).elim
        · exact (he hz).elim
      · rintro rfl
        exact ⟨Or.inl rfl,h.2.2.symm⟩
    rw [commonCount_mk,hi,Finset.card_singleton]

variable [Fintype G.edgeSet] {A : Type} [AddCommMonoid A]
    (f : ℕ → A) {s : Finset V}

omit hd in
private theorem weights_three (h : tri G a b c) (hs : sealed G {a,b,c}) :
    ∑ e ∈ internal G {a,b,c}, f (commonCount G e) = 3 • f 1 := by
  have hac : tri G a c b := ⟨h.2.1,h.1,h.2.2.symm⟩
  have hbc : tri G b c a := ⟨h.2.2,h.1.symm,h.2.1.symm⟩
  have ha : sealed G {a,c,b} := by rw [Finset.pair_comm c b];exact hs
  have hb : sealed G {b,c,a} := by
    rw [Finset.pair_comm c a, Finset.insert_comm b a]; exact hs
  rw [three_sum h,isolated_count h hs,isolated_count hac ha,isolated_count hbc hb]
  simp only [show (3:ℕ) = 1+(1+1) from rfl,add_nsmul,one_nsmul]

private theorem weights_four (h : tri G a b c) (g : tri G a b d) (hn : c ≠ d) :
    ∑ e ∈ internal G {a,b,c,d}, f (commonCount G e) =
      if G.Adj c d then 6 • f 2 else f 2 + 4 • f 1 := by
  have hb : tri G b a c := ⟨h.1.symm,h.2.2,h.2.1⟩
  have gb : tri G b a d := ⟨g.1.symm,g.2.2,g.2.1⟩
  rw [four_sum h g hn,shared_count hd h g hn,side_count hd h g hn,
    side_count hd g h hn.symm,side_count hd hb gb hn,side_count hd gb hb hn.symm]
  by_cases he : G.Adj c d
  · have hi : commonCount G s(c,d) = 2 :=
      shared_count hd ⟨he,h.2.1.symm,g.2.1.symm⟩ ⟨he,h.2.2.symm,g.2.2.symm⟩ h.1.ne
    simp only [ite_eq_left he,ite_eq_left he.symm,hi,show (6:ℕ) = 1+(1+(1+(1+(1+1)))) from rfl, add_nsmul, one_nsmul]
  · simp only [ite_eq_right he,ite_eq_right (mt Adj.symm he),zero_add,show (4:ℕ) = 1+(1+(1+1)) from rfl, add_nsmul, one_nsmul]

/-- Every weight depending on the number of common neighbors
has these totals on the three possible supports. -/
theorem piece.weights (hs : piece G s) :
    ∑ e ∈ internal G s, f (commonCount G e) =
      byShape G s (3 • f 1) (f 2 + 4 • f 1) (6 • f 2) := by
  rcases hs with ⟨a,b,c,h,rfl,he⟩|⟨a,b,c,d,h,g,hn,rfl⟩
  · rw [byShape_triangle h,weights_three f h he]
  · rw [byShape_pair h g hn,weights_four hd f h g hn]

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
