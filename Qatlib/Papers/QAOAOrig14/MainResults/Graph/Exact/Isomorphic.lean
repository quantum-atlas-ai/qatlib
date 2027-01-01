/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Visit

@[expose] public section

/-!
# Uniqueness of the clipped graph up to marked relabeling
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable {p q : ℕ} {u v : V}

private theorem orient {g : Shape q} (h : represents G p s(u,v) g) :
    ∃ a : Fin g.1.val ≃ (↥(sitesAt G p u v)),
      g.2.1 = region a (treeEdges G p u v) ∧ Sym2.map (site a) g.2.2 = s(u,v) := by
  obtain ⟨u',v',e,h'⟩ := h
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h'
  have hs : sitesAt G p v u = sitesAt G p u v := by
    rw [sitesAt,sitesAt,Finset.union_comm]
  have ht : treeEdges G p v u = treeEdges G p u v := by
    rw [treeEdges,treeEdges,Sym2.eq_swap (a := v) (b := u),Finset.union_comm]
  rw [hs,ht] at h'
  exact h'

/-- Every pair of numberings of the same clipped, marked graph is
identified by the quotient used in Eq. (25). Orientation of the root
edge is immaterial. -/
theorem same_type {x y : Shape q} (hx : represents G p s(u,v) x)
    (hy : represents G p s(u,v) y) : sameShape x y := by
  obtain ⟨a,ha,he⟩ := orient hx
  obtain ⟨b,hb,hf⟩ := orient hy
  let i := a.trans b.symm
  have hi : site b ∘ i = site a := by
    funext z
    simp [i,site]
  have hm : Sym2.map (site b) ∘ Sym2.map i = Sym2.map (site a) := by
    rw [← hi]
    funext z
    induction z using Sym2.inductionOn with
    | _ u v => rfl
  refine ⟨i,?_,?_⟩
  · apply Finset.image_injective (Sym2.map.injective (site_injective b))
    rw [Finset.image_image,hm,ha,hb]
    have hc := fun (l r : V) (h : s(l,r) ∈ treeEdges G p u v) => tree_ends h
    exact (place_region a _ hc).trans (place_region b _ hc).symm
  apply Sym2.map.injective (site_injective b)
  exact (congrFun hm _).trans (he.trans hf.symm)

/-- In particular a finite representative recovered by local
traversal always gives the original symbolic histogram label. -/
theorem represented_label [Fintype V] [Fintype G.edgeSet] {D : ℕ}
    (hd : ∀ i, G.degree i ≤ D+1) (h : s(u,v) ∈ G.edgeFinset)
    {x : Shape (2 * widthSum D p)} (hx : represents G p s(u,v) x) :
    Quotient.mk (shapeSetoid _) x = label hd p ⟨s(u,v),h⟩ := by
  obtain ⟨y,hy,he⟩ := label_witness hd p ⟨s(u,v),h⟩
  exact (Quotient.sound (same_type hx hy)).trans he

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
