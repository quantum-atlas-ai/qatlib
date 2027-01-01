/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Isomorphic
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Census

@[expose] public section

/-!
# Classifying each visited edge by a fixed finite shape table
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Qatlib.Papers.QAOADepthCut22.MainResults Circuit
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable {D q p : ℕ} {u v : V}

/-- Number a bounded set of visited sites and store both its edges
and its distinguished pair. The lookup domain has fixed finite
size at fixed depth and degree. -/
def numbered (S : Finset V) (E : Finset (Sym2 V))
    (hs : S.card ≤ q) (hu : u ∈ S) (hv : v ∈ S) : Shape q :=
  let b : Fin S.card ≃ S := Hyper.enumerate rfl
  ⟨⟨S.card,Nat.lt_succ_of_le hs⟩,region b E,
    s(b.symm ⟨u,hu⟩,b.symm ⟨v,hv⟩)⟩

private theorem numbered_spec (S : Finset V) (E : Finset (Sym2 V))
    (hs : S.card ≤ q) (hu : u ∈ S) (hv : v ∈ S)
    (he : S = sitesAt G p u v) (hf : E = treeEdges G p u v) :
    represents G p s(u,v) (numbered S E hs hu hv) := by
  subst S E
  let b : Fin (sitesAt G p u v).card ≃ sitesAt G p u v := Hyper.enumerate rfl
  refine ⟨u,v,rfl,b,rfl,?_⟩
  change Sym2.map (site b) s(b.symm ⟨u,hu⟩,b.symm ⟨v,hv⟩) = s(u,v)
  simp [site]

variable (hd : ∀ i, G.degree i ≤ D+1)

/-- One local read followed by a fixed table lookup on the numbered
shape. The reported count includes every recursive visit. -/
def classify (p : ℕ) (h : G.Adj u v) : Kind (2 * widthSum D p) × ℕ :=
  let g := gather G p u v
  have he : g.1 = sitesAt G p u v := (gather_data _ _ _).1
  have hs : g.1.card ≤ 2 * widthSum D p := he.symm ▸ radius_bound hd h p
  have hu : u ∈ g.1 := he.symm ▸ Finset.mem_union_left _ (root_mem G p v u)
  have hv : v ∈ g.1 := he.symm ▸ Finset.mem_union_right _ (root_mem G p u v)
  (Quotient.mk (shapeSetoid _) (numbered g.1 g.2.1 hs hu hv),g.2.2)

/-- Each classification costs a bounded number of visits. -/
theorem classify_count (h : G.Adj u v) :
    (classify hd p h).2 ≤ 2 * widthSum D p :=
  gather_count hd h p

variable [Fintype V] [Fintype G.edgeSet]

/-- The local computation recovers the original isomorphism class
defined by the physical edge, without computing any angle-dependent
quantity to choose the representative. -/
theorem classify_exact (h : G.Adj u v) :
    (classify hd p h).1 = label hd p ⟨s(u,v),by simpa using h⟩ := by
  apply represented_label hd
  exact numbered_spec _ _ _ _ _ (gather_data _ _ _).1 (gather_data _ _ _).2

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
