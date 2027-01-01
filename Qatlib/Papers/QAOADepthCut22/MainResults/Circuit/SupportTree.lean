/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Radius

@[expose] public section

/-!
# The effective graph is a tree

The graph on the actual support keeps precisely the central and
downward edges. It is connected, and under the girth assumption
it has one fewer edge than vertices. Regularity is only needed
to identify the uniform number of children.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open SimpleGraph
open scoped ENat

variable {V : Type} {G : SimpleGraph V} {p k : ℕ} {u v w x : V}
variable [DecidableEq V] [G.LocallyFinite]

private theorem down_count (hg : LargeGirth G k) (u v : V) :
    (downward G k u v).card + 1 = (branch G k u v).card := by
  induction k generalizing u v with
  | zero => simp [downward,branch]
  | succ k ih =>
    have hg' := hg.mono (Nat.le_succ k)
    change ((children G u v).biUnion (attached G k v)).card + 1 = _
    rw [Finset.card_biUnion (attached_disjoint hg u v),branch,
      Finset.card_insert_of_notMem (root_not_below hg' u v),Finset.card_biUnion (siblings hg u v)]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [attached, Finset.card_insert_of_notMem
      (incoming_not_mem hg' (mem_children.mp hw).2), ih hg']

/-- The exact number of effective edges plus one is the support size. -/
theorem treeEdges_card (hg : LargeGirth G p) (a : G.Adj u v) :
    (treeEdges G p u v).card + 1 = (sitesAt G p u v).card := by
  rw [treeEdges,Finset.card_insert_of_notMem (central_not_mem hg a),
    Finset.card_union_of_disjoint (downward_disjoint hg a),
    sitesAt,Finset.card_union_of_disjoint (halves hg a),
    ← down_count hg v u, ← down_count hg u v]
  omega

private theorem spread {P : V → Prop} (h : P v)
    (step : ∀ a b, s(a,b) ∈ downward G k u v → P a → P b) :
    ∀ x ∈ branch G k u v, P x := by
  induction k generalizing u v with
  | zero => simpa [branch] using! h
  | succ k ih =>
    intro x hx
    rcases mem_branch_succ.mp hx with rfl|⟨w,hw,hx⟩
    · exact h
    have to_child : s(v,w) ∈ downward G (k+1) u v :=
      mem_downward_succ.mpr ⟨w,hw,Finset.mem_insert_self _ _⟩
    exact ih (step v w to_child h) (fun a b hab => step a b
      (mem_downward_succ.mpr ⟨w,hw,Finset.mem_insert_of_mem hab⟩)) x hx

/-- The graph of selected interactions on the computed support. -/
def supportGraph (G : SimpleGraph V) [G.LocallyFinite] (p : ℕ) (u v : V) :
    SimpleGraph ↥(sitesAt G p u v) :=
  (fromEdgeSet (↑(treeEdges G p u v) : Set (Sym2 V))).induce (sitesAt G p u v)

theorem support_connected (p : ℕ) (a : G.Adj u v) :
    (supportGraph G p u v).Connected := by
  let H := supportGraph G p u v
  let l : ↥(sitesAt G p u v) := ⟨u,Finset.mem_union_left _ (root_mem _ _ _ _)⟩
  let P : V → Prop := fun x => ∀ h : x ∈ sitesAt G p u v, H.Reachable l ⟨x,h⟩
  have hu : P u := fun _ => Reachable.refl l
  have step (x y) (e : s(x,y) ∈ treeEdges G p u v) (hx : P x) : P y := by
    intro hy
    apply (hx (tree_ends e).1).trans
    apply Adj.reachable
    apply induce_adj.mpr
    exact (fromEdgeSet_adj _).mpr ⟨e,(show G.Adj x y from tree_edge a e).ne⟩
  have hv : P v := step u v (Finset.mem_insert_self _ _) hu
  have left := spread (G := G) (k := p) (u := v) hu
    (fun x y h => step x y (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
  have right := spread (G := G) (k := p) (u := u) hv
    (fun x y h => step x y (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
  have reached (x : ↥(sitesAt G p u v)) : H.Reachable l x :=
    ((Finset.mem_union.mp x.property).elim (left _) (right _)) x.property
  let _ : Nonempty ↥(sitesAt G p u v) := ⟨l⟩
  exact ⟨fun x y => (reached x).symm.trans (reached y)⟩

/-- The graph on which the readout is evaluated is a tree at all
depths satisfying the paper's strict girth hypothesis. -/
theorem support_isTree (hg : LargeGirth G p) (a : G.Adj u v) :
    (supportGraph G p u v).IsTree := by
  let H := supportGraph G p u v
  have map (e : Sym2 ↥(sitesAt G p u v)) (h : e ∈ H.edgeSet) :
      Sym2.map Subtype.val e ∈ treeEdges G p u v := by
    induction e using Sym2.inductionOn with
    | _ i j => exact ((fromEdgeSet_adj _).mp (induce_adj.mp ((H.mem_edgeSet).mp h))).1
  let f : H.edgeSet → ↥(treeEdges G p u v) := fun e => ⟨_,map e e.property⟩
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val he))
  have hc := support_connected p a
  refine isTree_iff_connected_and_card.mpr ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have he := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := ↥(treeEdges G p u v)), Fintype.card_coe] at he
  rw [Nat.card_eq_fintype_card (α := ↥(sitesAt G p u v)), Fintype.card_coe, ← treeEdges_card hg a]
  exact Nat.succ_le_succ he

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
