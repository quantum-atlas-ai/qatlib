/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.QuantumNeighborSearch
import Qatlib.Papers.GraphConnect03.MatrixLower.EdgeSwitchLoads
import Qatlib.Papers.GraphConnect03.ListLower.LayerMoveLoads

set_option warningAsError true

namespace QatlibTests.Papers.GraphConnect03

open scoped ENNReal
open Qatlib.Papers.GraphConnect03.MainResults.Defs
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
open Qatlib.Papers.GraphConnect03.ListLower

/-- The graph of one undirected edge on two vertices. -/
private def unitEdge : UndirectedMatrix 2 :=
  ⟨fun u v => decide (u ≠ v), fun u v => by simp [ne_comm], fun u => by simp⟩

/-- The concrete traversal has a one-third decision error bound at the logarithmic retry count
and a query budget on that same costed law. -/
example :
    ∃ l : ℕ,
      let r := 4 * ((6 * (2 : ℕ)).log2 + 1)
      let row : Vertex 2 → Fin 2 → Option (Vertex 2) :=
        fun u v => if unitEdge.adj u v then some v else none
      let run := randomizedDFS (quantumNeighbor (by decide) row l r 1 1)
        4 (initState (0 : Vertex 2))
      event run (fun out => ¬ (out.1.visited = Finset.univ ↔ unitEdge.Connected)) ≤
        ENNReal.ofReal (1 / 3) ∧
      BoundedBy run (4 * (r * (2 + qSearchWindow l) + 1)) := by
  classical
  obtain ⟨l, _, h, hq⟩ := matrix_connectivity_with_error unitEdge 0
  exact ⟨l, h, hq⟩

/-- Two layers with three ports each have eight distinct ordered neighbor-table moves. -/
example :
    ((layerMoves (fun (_ : ZMod 2) (_ : Bool) => (0 : ZMod 3))).image
      (movedNeighbor (fun _ => false) (fun _ _ => 0))).card = 8 := by
  classical
  exact distinct_layer_neighbors_card (fun _ => false) (fun _ _ => 0)

end QatlibTests.Papers.GraphConnect03
