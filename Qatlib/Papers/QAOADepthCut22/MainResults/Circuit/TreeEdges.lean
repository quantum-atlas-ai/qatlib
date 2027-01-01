/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Disjoint

@[expose] public section

/-!
# Edges retained by the two rooted branches

At depth zero the branch has one vertex and no downward edge.
Each child contributes its incoming edge and its own downward
edges. The central edge is inserted just once. These definitions
do not add edges between boundary vertices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open SimpleGraph
open scoped ENat

variable {V : Type} {G : SimpleGraph V} {p k : ℕ} {u v w x : V}
variable [DecidableEq V] [G.LocallyFinite]

variable {a b : V}

/-- Downward edges on the `v` side, excluding the incoming edge
from `u`. -/
def downward (G : SimpleGraph V) [G.LocallyFinite] : ℕ → V → V → Finset (Sym2 V)
  | 0, _, _ => ∅
  | k+1, u, v => (children G u v).biUnion fun w => insert s(v,w) (downward G k v w)

/-- The edges of a branch with its incoming edge. -/
def attached (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) (u v : V) :=
  insert s(u,v) (downward G k u v)

/-- The edges used for the computation in Fig. 2. -/
def treeEdges (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) (u v : V) :=
  insert s(u,v) (downward G k v u ∪ downward G k u v)

theorem mem_downward_succ {e : Sym2 V} :
    e ∈ downward G (k+1) u v ↔ ∃ w ∈ children G u v, e ∈ attached G k v w := by
  rw [downward,Finset.mem_biUnion]
  rfl

/-- Every downward edge connects two vertices of its branch. -/
theorem downward_ends (h : s(a,b) ∈ downward G k u v) :
    a ∈ branch G k u v ∧ b ∈ branch G k u v := by
  induction k generalizing u v a b with
  | zero => simp [downward] at h
  | succ k ih =>
    obtain ⟨w,hw,h⟩ := mem_downward_succ.mp h
    have ht (x) (hx : x ∈ branch G k v w) : x ∈ branch G (k+1) u v :=
      mem_branch_succ.mpr (Or.inr ⟨w,hw,hx⟩)
    rcases Finset.mem_insert.mp h with he | h'
    · have hr := root_mem G (k+1) u v
      have hc := ht w (root_mem G k v w)
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hr,hc⟩
      · exact ⟨hc,hr⟩
    · exact ⟨ht a (ih h').1,ht b (ih h').2⟩

theorem attached_ends (h : s(a,b) ∈ attached G k u v) :
    (a ∈ branch G k u v ∨ b ∈ branch G k u v) ∧
      (a = u ∨ a ∈ branch G k u v) ∧ (b = u ∨ b ∈ branch G k u v) := by
  rcases Finset.mem_insert.mp h with he | h'
  · have hr := root_mem G k u v
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨Or.inr hr,Or.inl rfl,Or.inr hr⟩
    · exact ⟨Or.inl hr,Or.inr hr,Or.inl rfl⟩
  · obtain ⟨ha,hb⟩ := downward_ends h'
    exact ⟨Or.inl ha,Or.inr ha,Or.inr hb⟩

/-- The incoming edge is excluded from the internal product. -/
theorem incoming_not_mem (hg : LargeGirth G k) (ha : G.Adj u v) :
    s(u,v) ∉ downward G k u v :=
  fun h => parent_not_mem hg ha (downward_ends h).1

theorem attached_disjoint (hg : LargeGirth G (k+1)) (u v : V) :
    (↑(children G u v) : Set V).PairwiseDisjoint fun w => attached G k v w := by
  intro w hw x hx hne
  have hd := Finset.disjoint_left.mp (siblings hg u v hw hx hne)
  have hn := parent_not_mem (hg.mono (Nat.le_succ k)) (mem_children.mp hw).2
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro h₁ h₂
    obtain ⟨-,ha,hb⟩ := attached_ends h₂
    rcases (attached_ends h₁).1 with h | h
    · exact ha.elim (fun he => hn (he ▸ h)) (hd h)
    · exact hb.elim (fun he => hn (he ▸ h)) (hd h)

theorem downward_disjoint (hg : LargeGirth G k) (ha : G.Adj u v) :
    Disjoint (downward G k v u) (downward G k u v) := by
  rw [Finset.disjoint_left]
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro h₁ h₂
    exact Finset.disjoint_left.mp (halves hg ha) (downward_ends h₁).1 (downward_ends h₂).1

theorem central_not_mem (hg : LargeGirth G k) (ha : G.Adj u v) :
    s(u,v) ∉ downward G k v u ∪ downward G k u v := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · rw [Sym2.eq_swap] at h
    exact incoming_not_mem hg ha.symm h
  · exact incoming_not_mem hg ha h

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
