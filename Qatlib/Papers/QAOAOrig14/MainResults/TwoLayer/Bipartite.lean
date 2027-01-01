/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Error
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Monotone
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Census
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

/-!
# The MaxCut denominator on bipartite graphs

A bipartite coloring supplies a bit string attaining the edge count.
Keep the denominator explicit when a graph fails to be bipartite.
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

open Graph Optimization

variable [Fintype V] [Fintype G.edgeSet]

/-- The maximum cut in the original graph equals the maximum over the
classical strings used by the clause objective. -/
theorem best_cut :
    IsGreatest (Set.range (cut G.edgeFinset)) (best (instanceOf G)) := by
  have he : best (instanceOf G) = Finset.univ.sup' Finset.univ_nonempty (cut G.edgeFinset) :=
    by rw [best,instance_cost]
  rw [he]
  refine ⟨?_,fun _ h => ?_⟩
  · obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (cut G.edgeFinset)
    exact ⟨x,hx.symm⟩
  · obtain ⟨x,rfl⟩ := h
    exact Finset.le_sup' _ (Finset.mem_univ x)

/-- The best cut cannot contain more edges than the graph. -/
theorem cut_ceiling : best (instanceOf G) ≤ G.edgeFinset.card := by
  obtain ⟨x,hx⟩ := (best_cut (G := G)).1
  rw [← hx,← instance_cost]
  simpa only [Fintype.card_coe] using ((instanceOf G).cost_range x).2

/-- A bipartite coloring produces a legal cut containing every edge. -/
theorem bipartite_cut (hb : G.IsBipartite) :
    best (instanceOf G) = G.edgeFinset.card := by
  let x : G.Coloring Bool := hb.toColoring (by simp)
  have he : cut G.edgeFinset x = G.edgeFinset.card := by
    have hs (e : Sym2 V) (h : e ∈ G.edgeFinset) : (1 - parity x e) / 2 = 1 := by
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [cut_indicator,ite_eq_right (x.valid (SimpleGraph.mem_edgeFinset.mp h))]
    simpa [cut] using (Finset.sum_congr (s₁ := G.edgeFinset) rfl hs)
  exact le_antisymm cut_ceiling (best_cut.2 ⟨x,he⟩)

/-- The finite normalized score of the best depth-two circuit. -/
def cutRatio (G : SimpleGraph V) [Fintype G.edgeSet] :=
  maximum (instanceOf G) 2 / best (instanceOf G)

variable [Nonempty V] [G.LocallyFinite] (hd : G.IsRegularOfDegree 3)

include hd in
omit [DecidableEq V] in
/-- A nonempty cubic graph has at least one edge and at least as many
edges as vertices. -/
theorem edge_count :
    0 < G.edgeFinset.card ∧ Fintype.card V ≤ G.edgeFinset.card := by
  have h := Cubic.edge_number hd
  have hp : 0 < Fintype.card V := Fintype.card_pos
  omega

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
