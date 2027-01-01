/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Tree
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Exceptions

@[expose] public section

/-!
# A common depth-two response on every nonexceptional edge

Use a fourteen-qubit circuit on the marked tree (36) itself. No
high-girth hypothesis is imposed on the rest of the input graph.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

open Graph

/-- A numbering of the fourteen fixed local coordinates. -/
def numbering : Node ≃ Fin 14 := Fintype.equivOfCardEq (by rw [node_card,Fintype.card_fin])

/-- Physical central-edge expectation on the finite tree of (36). -/
def response (β γ : Fin 2 → ℝ) :=
  (value β γ (tree numbering) (center numbering)).re

private def ontoImage (f : Fin 14 → V) (hf : Function.Injective f) :
    Fin 14 ≃ ↥(Finset.univ.image f) :=
  Equiv.ofBijective (fun i => ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i,rfl⟩⟩

variable [Fintype V] (β γ : Fin 2 → ℝ)

/-- An injective relabeling preserves the physical tree response exactly. -/
theorem response_invariant (f : Node → V) (hf : Function.Injective f) :
    (value β γ (tree f) (center f)).re = response β γ := by
  let a := ontoImage (f ∘ numbering.symm) (hf.comp numbering.symm.injective)
  have he : site a ∘ numbering = f := by
    funext i
    change f (numbering.symm (numbering i)) = f i
    rw [Equiv.symm_apply_apply]
  have hx : place a (tree numbering) = tree f := by rw [place,tree_map,he]
  have hy : Sym2.map (site a) (center numbering) = center f := by
    change center (site a ∘ numbering) = _
    rw [he]
  rw [response,← value_place a,hx,hy]

variable [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 3)

include hd in
/-- At a good edge the expectation is exactly the common response
simultaneously for all four variational angles. -/
theorem edge_response {e : Sym2 V} (h : e ∈ G.edgeFinset) (hn : e ∉ exceptions G) :
    edgeScore G β γ e = response β γ := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have ha : G.Adj u v := SimpleGraph.mem_edgeFinset.mp h
    obtain ⟨hu,hv⟩ := safe_of_outside G ha hn
    rw [← response_invariant β γ _ (node_injective hd ha hu hv),tree_cone]
    change edgeScore G β γ s(u,v) = (value β γ (treeEdges G 2 u v) s(u,v)).re
    rw [← edge_expect,← Complex.ofReal_re ((distribution β γ G).expect _),
      local_score β γ ha,value,heisenberg]
    rfl

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
