/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.TreeEdges

@[expose] public section

/-!
# Actual graph edges seen by the circuit

A depth-`p+1` computation on an edge uses every graph edge incident
to a site at radius at most `p`. Both endpoints lie within radius
`p+1`. Neither assertion needs a girth hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open SimpleGraph
open scoped ENat

variable {V : Type} {G : SimpleGraph V} {p k : ℕ} {u v w x : V}
variable [DecidableEq V] [G.LocallyFinite]

variable {y : V}

theorem downward_edge {e : Sym2 V} (he : e ∈ downward G p u v) : e ∈ G.edgeSet := by
  induction p generalizing u v with
  | zero => simp [downward] at he
  | succ k ih =>
    obtain ⟨w,hw,h⟩ := mem_downward_succ.mp he
    rcases Finset.mem_insert.mp h with rfl | he
    · exact (mem_children.mp hw).2
    · exact ih he

theorem tree_edge {e : Sym2 V} (a : G.Adj u v) (he : e ∈ treeEdges G p u v) :
    e ∈ G.edgeSet := by
  rcases Finset.mem_insert.mp he with rfl | h
  · exact a
  · exact (Finset.mem_union.mp h).elim downward_edge downward_edge

/-- Every edge in the program has both endpoints in the selected sites. -/
theorem tree_ends (he : s(x,y) ∈ treeEdges G p u v) :
    x ∈ sitesAt G p u v ∧ y ∈ sitesAt G p u v := by
  rcases Finset.mem_insert.mp he with h | h
  · have h₁ : u ∈ sitesAt G p u v := Finset.mem_union_left _ (root_mem _ _ _ _)
    have h₂ : v ∈ sitesAt G p u v := Finset.mem_union_right _ (root_mem _ _ _ _)
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₂,h₁⟩
  · rcases Finset.mem_union.mp h with h|h
    · exact ⟨Finset.mem_union_left _ (downward_ends h).1,Finset.mem_union_left _ (downward_ends h).2⟩
    · exact ⟨Finset.mem_union_right _ (downward_ends h).1,Finset.mem_union_right _ (downward_ends h).2⟩

private theorem at_root (u : V) (a : G.Adj v y) :
    s(v,y) ∈ attached G (p+1) u v := by
  by_cases h : y = u
  · subst y
    exact Finset.mem_insert.mpr (Or.inl Sym2.eq_swap)
  · exact Finset.mem_insert.mpr (Or.inr (mem_downward_succ.mpr
      ⟨y, mem_children.mpr ⟨h,a⟩, Finset.mem_insert_self _ _⟩))

private theorem incident_branch (hx : x ∈ branch G p u v) (a : G.Adj x y) :
    s(x,y) ∈ attached G (p+1) u v := by
  induction p generalizing u v with
  | zero =>
    have h : x = v := Finset.mem_singleton.mp hx
    subst x
    exact at_root _ a
  | succ k ih =>
    rcases mem_branch_succ.mp hx with rfl|⟨w,hw,hx⟩
    · exact at_root _ a
    · exact Finset.mem_insert.mpr (Or.inr (mem_downward_succ.mpr ⟨w,hw,ih hx⟩))

/-- The next edge set contains every adjacency at a previously
reached site, including the central edge. -/
theorem incident (hx : x ∈ sitesAt G p u v) (a : G.Adj x y) :
    s(x,y) ∈ treeEdges G (p+1) u v := by
  rcases Finset.mem_union.mp hx with h|h
  · rcases Finset.mem_insert.mp (incident_branch h a) with he|he
    · exact Finset.mem_insert.mpr (Or.inl (he.trans Sym2.eq_swap))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ he))
  · rcases Finset.mem_insert.mp (incident_branch h a) with he|he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ he))

theorem sitesAt_mono (h : k ≤ p) (x : V) (hx : x ∈ sitesAt G k u v) :
    x ∈ sitesAt G p u v := by
  have inc (i : ℕ) (a b : V) : branch G i a b ⊆ branch G (i+1) a b := by
    induction i generalizing a b with
    | zero => exact Finset.singleton_subset_iff.mpr (root_mem _ _ _ _)
    | succ j ih =>
      intro z hz
      rcases mem_branch_succ.mp hz with he|⟨w,hw,hz⟩
      · exact mem_branch_succ.mpr (Or.inl he)
      · exact mem_branch_succ.mpr (Or.inr ⟨w,hw,ih _ _ hz⟩)
  induction h with
  | refl => exact hx
  | step h ih => exact Finset.union_subset_union (inc _ _ _) (inc _ _ _) ih

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
