/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Incidence
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cancellation

@[expose] public section

/-!
# Distance and boundary of the edge neighbourhood

Site support is the full radius-`p` set. For a positive depth, the
cost edges used by the circuit are exactly the edges incident to
the strictly smaller radius-`p-1` set. This distinction matters on
cycles of length `2p+2`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open SimpleGraph
open scoped ENat

variable {V : Type} {G : SimpleGraph V} {p k : ℕ} {u v w x : V}
variable [DecidableEq V] [G.LocallyFinite]

theorem near_sites (h : near G.Adj (fun y => y = u ∨ y = v) p x) :
    x ∈ sitesAt G p u v := by
  induction p generalizing x with
  | zero => simpa [sitesAt,branch,near] using! h
  | succ k ih =>
    rw [near] at h
    rcases h with (rfl|rfl)|⟨y,a,h⟩
    · exact Finset.mem_union_left _ (root_mem _ _ _ _)
    · exact Finset.mem_union_right _ (root_mem _ _ _ _)
    · exact (tree_ends (incident (ih h) a.symm)).2

private theorem branch_distance (hx : x ∈ branch G p u v) : G.edist x v ≤ p := by
  induction p generalizing u v with
  | zero =>
    have he : x = v := Finset.mem_singleton.mp hx
    simp [he]
  | succ k ih =>
    rcases mem_branch_succ.mp hx with rfl|⟨w,hw,hx⟩
    · simp
    · apply (G.edist_triangle (v := w)).trans
      rw [edist_eq_one_iff_adj.mpr (mem_children.mp hw).2.symm,Nat.cast_succ]
      exact add_le_add_left (ih hx) _

omit [DecidableEq V] [G.LocallyFinite] in
private theorem walk_near {r : V → Prop} (hr : r v) (q : G.Walk x v) (hq : q.length ≤ p) :
    near G.Adj r p x := by
  induction p generalizing x with
  | zero =>
    cases q with
    | nil => exact hr
    | cons => simp at hq
  | succ k ih =>
    rw [near]
    cases q with
    | nil => exact Or.inl hr
    | cons a q =>
      rw [Walk.length_cons] at hq
      exact Or.inr ⟨_,a,ih q (Nat.le_of_succ_le_succ hq)⟩

omit [DecidableEq V] [G.LocallyFinite] in
private theorem distance_near {r : V → Prop} (hr : r v) (h : G.edist x v ≤ p) :
    near G.Adj r p x := by
  obtain ⟨q,hq⟩ := exists_walk_of_edist_ne_top (h.trans_lt (by simp)).ne
  exact walk_near hr q (by exact_mod_cast hq.trans_le h)

/-- Exactly the vertices within `p` edges of at least one endpoint,
including both endpoints at depth zero. -/
theorem sitesAt_iff : x ∈ sitesAt G p u v ↔ G.edist x u ≤ p ∨ G.edist x v ≤ p := by
  constructor
  · intro hx
    exact (Finset.mem_union.mp hx).imp branch_distance branch_distance
  · intro h
    apply near_sites
    exact h.elim (distance_near (Or.inl rfl)) (distance_near (Or.inr rfl))

private theorem one_inner {y : V} (h : s(x,y) ∈ downward G (p+1) u v) :
    x ∈ branch G p u v ∨ y ∈ branch G p u v := by
  induction p generalizing u v with
  | zero =>
    obtain ⟨w,_,hw⟩ := mem_downward_succ.mp h
    simp only [attached,downward,Finset.mem_insert,Finset.notMem_empty,or_false,Sym2.eq_iff] at hw
    rw [branch]
    rcases hw with ⟨rfl,_⟩|⟨_,rfl⟩ <;> simp
  | succ k ih =>
    obtain ⟨w,hw,h⟩ := mem_downward_succ.mp h
    rcases Finset.mem_insert.mp h with he|he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,_⟩|⟨_,rfl⟩
      · exact Or.inl (root_mem _ _ _ _)
      · exact Or.inr (root_mem _ _ _ _)
    · exact (ih he).imp (fun h => mem_branch_succ.mpr (Or.inr ⟨w,hw,h⟩))
        (fun h => mem_branch_succ.mpr (Or.inr ⟨w,hw,h⟩))

/-- Exact incidence criterion. No edge joining two outer boundary
vertices is needed by the effective cost. -/
theorem treeEdges_iff {y : V} (a : G.Adj u v) :
    s(x,y) ∈ treeEdges G (p+1) u v ↔
      G.Adj x y ∧ (x ∈ sitesAt G p u v ∨ y ∈ sitesAt G p u v) := by
  constructor
  · intro h
    refine ⟨tree_edge a h,?_⟩
    rcases Finset.mem_insert.mp h with he | h
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl (Finset.mem_union_left _ (root_mem _ _ _ _))
      · exact Or.inl (Finset.mem_union_right _ (root_mem _ _ _ _))
    rcases Finset.mem_union.mp h with h|h
    · exact (one_inner h).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · exact (one_inner h).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  · rintro ⟨ha,hx|hy⟩
    · exact incident hx ha
    · rw [Sym2.eq_swap]
      exact incident hy ha.symm

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
