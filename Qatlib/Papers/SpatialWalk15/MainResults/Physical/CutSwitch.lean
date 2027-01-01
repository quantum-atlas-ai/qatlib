/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DirectedEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact increment of two crossing edges

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}


/-- Choices of the second internal edge which allow both insertions.
The first internal edge is oriented from u to v. -/
def partners (G : SimpleGraph V) (S : Finset V) (u v : V) :=
  (arrows G Sᶜ Sᶜ).filter (fun p => ¬G.Adj u p.1 ∧ ¬G.Adj v p.2)

/-- One oriented two-switch at this cut. -/
structure Pair (G : SimpleGraph V) (S : Finset V) (u v x y : V) : Prop where
  /-- Both endpoints of uv are inside the set. -/
  left : (u,v) ∈ arrows G S S
  /-- Both endpoints of xy are outside and give available cross edges. -/
  right : (x,y) ∈ partners G S u v

/-- Explicit membership conditions for the second edge. -/
theorem partner_iff : (x,y) ∈ partners G S u v ↔
    x ∉ S ∧ y ∉ S ∧ G.Adj x y ∧ ¬G.Adj u x ∧ ¬G.Adj v y := by
  simp [partners,mem_arrows,and_assoc]

/-- A pair as above satisfies the full set of reversibility conditions. -/
theorem Pair.valid (h : Pair G S u v x y) : Valid G u v x y := by
  obtain ⟨hu,hv,he⟩ := mem_arrows.mp h.left
  obtain ⟨hx,hy,hf,h₁,h₂⟩ := partner_iff.mp h.right
  have hn : Regular.removed G u v x y ≤ G :=
    ((erase G u v).deleteEdges_le _).trans (G.deleteEdges_le _)
  refine ⟨he,erase_adj.mpr ⟨hf,?_⟩,?_,?_,fun h => h₁ (hn h),?_⟩
  · rw [ne_eq,Sym2.eq_iff]
    grind
  · grind
  · grind
  rw [put,sup_adj,edge_adj]
  rintro (h|⟨h,_⟩)
  · exact h₂ (hn h)
  have := he.ne
  grind

/-- Deleting the two internal edges does not change a crossing adjacency. -/
theorem Pair.unchanged (h : Pair G S u v x y) (hi : i ∈ S) (hw : w ∉ S) :
    (Regular.removed G u v x y).Adj i w ↔ G.Adj i w := by
  obtain ⟨hu,hv,_⟩ := mem_arrows.mp h.left
  obtain ⟨hx,hy,_⟩ := partner_iff.mp h.right
  rw [Regular.removed,erase_adj,erase_adj,ne_eq,ne_eq,Sym2.eq_iff,Sym2.eq_iff]
  grind

/-- The directed cross set increases by precisely the two new pairs. -/
theorem Pair.new_cut (h : Pair G S u v x y) :
    arrows (swapped G u v x y) S Sᶜ =
      insert (u,x) (insert (v,y) (arrows G S Sᶜ)) := by
  obtain ⟨hu,hv,_⟩ := mem_arrows.mp h.left
  obtain ⟨hx,hy,_⟩ := partner_iff.mp h.right
  ext ⟨i,w⟩
  simp only [mem_arrows,Finset.mem_insert,Prod.mk.injEq,Finset.mem_compl]
  by_cases hi : i ∈ S
  · by_cases hw : w ∈ S
    · grind
    rw [swapped,put,sup_adj,put,sup_adj,edge_adj,edge_adj,h.unchanged hi hw]
    grind
  grind

/-- The switch increases the cut size by two. -/
theorem Pair.increase (h : Pair G S u v x y) : cut (swapped G u v x y) S = cut G S+2 := by
  obtain ⟨_,_,he⟩ := mem_arrows.mp h.left
  obtain ⟨_,_,_,ha,hb⟩ := partner_iff.mp h.right
  have h₁ : (v,y) ∉ arrows G S Sᶜ := fun ht => hb (mem_arrows.mp ht).2.2
  have h₂ : (u,x) ∉ insert (v,y) (arrows G S Sᶜ) := by
    rw [Finset.mem_insert,Prod.mk.injEq]
    exact fun ht => ht.elim (fun e => he.ne e.1) (fun e => ha (mem_arrows.mp e).2.2)
  rw [cut,h.new_cut,Finset.card_insert_of_notMem h₂,Finset.card_insert_of_notMem h₁,cut]

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
