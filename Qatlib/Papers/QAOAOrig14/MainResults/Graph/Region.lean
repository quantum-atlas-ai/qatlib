/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Relabel

@[expose] public section

/-!
# Recovering a marked subgraph on consecutive wires

Choose any enumeration of the active sites and pull each edge back
to that interval. The chosen enumeration need not be canonical.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

open Qatlib.Papers.QAOADepthCut22.MainResults
open Definitions
variable {k : ℕ} {S : Finset V} (a : Fin k ≃ S)


/-- Local labels of the edges that the embedding sends into E. -/
def region (E : Finset (Sym2 V)) : Finset (Sym2 (Fin k)) :=
  Finset.univ.filter fun e => Sym2.map (site a) e ∈ E

omit [DecidableEq V] in
/-- A covered edge has a representative on the small register. -/
theorem has_label {e : Sym2 V} (h : ∀ u v, e = s(u,v) → u ∈ S ∧ v ∈ S) :
    ∃ z : Sym2 (Fin k), Sym2.map (site a) z = e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨hu,hv⟩ := h u v rfl
    refine ⟨s(a.symm ⟨u,hu⟩,a.symm ⟨v,hv⟩),?_⟩
    simp [site]

/-- Placing a covered edge family back on the original register gives
the original family exactly. -/
theorem place_region (E : Finset (Sym2 V))
    (h : ∀ u v, s(u,v) ∈ E → u ∈ S ∧ v ∈ S) : place a (region a E) = E := by
  ext e
  constructor
  · intro he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hz).2
  · intro he
    obtain ⟨z,hz⟩ := has_label a (e := e) (by rintro i j rfl;exact h _ _ he)
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hz]⟩,hz⟩

variable [Fintype V] (β γ : Fin p → ℝ)

/-- The clipped cost determines the physical score as an independent
finite-register calculation. -/
theorem assigned {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]
    (h : G.Adj u v) (ha : S = sitesAt G p u v) (e : Sym2 (Fin k))
    (he : Sym2.map (site a) e = s(u,v)) :
    ((distribution β γ G).expect (score s(u,v)) : ℂ) =
      value β γ (region a (treeEdges G p u v)) e := by
  have hs : place a (region a (treeEdges G p u v)) = treeEdges G p u v :=
    place_region a _ (by rw [ha];exact fun _ _ he => tree_ends he)
  rw [← value_place a,hs,he,local_score β γ h,value,heisenberg]
  rfl

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
