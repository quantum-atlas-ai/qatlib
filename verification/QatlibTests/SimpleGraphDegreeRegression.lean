/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery.GraphDegreeBound

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
open Qatlib.Papers.ApproxDegree20.MainResults.Definitions
open Qatlib.Concepts.QueryComplexity.TriangleDegreeBounds (gf2Degree)

example : Fintype.card (Edge 3) = 3 := by simpa using card_edge 3

example : quantumQueryCost fixedEdgeProjection ≤ 1 ∧
    ¬ RelabelInvariant (fun G => fixedEdgeProjection (legacyGraphInput G)) :=
  ⟨fixed_edge_scope_witness.2.2,fixed_edge_scope_witness.2.1⟩

example (P : SimpleMonotoneGraphProperty 4) {c : ℝ} (hc : 0 ≤ c)
    (h : c * (4 : ℝ)^2 ≤ gf2Degree P.queryFunction) :
    Real.sqrt c * 4 ≤ (6 * (3 + 2 * Real.sqrt 2)) * quantumQueryCost P.queryFunction :=
  graph_query_cost_of_degree_floor P hc h
