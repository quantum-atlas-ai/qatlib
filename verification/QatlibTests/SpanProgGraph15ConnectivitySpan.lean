/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpanProgGraph15.MainResults.ConnectivitySpan
import Mathlib.Tactic.FinCases

open Qatlib.Papers.SpanProgGraph15.MainResults
open Qatlib.Papers.SpanProgGraph15.MainResults

noncomputable section

/-- In the complete graph on two vertices every vertex is reachable from the
paper's vertex `1`. -/
private theorem complete_two_reachable :
    ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Reachable (connZero 2 (by decide)) v := by
  intro v
  fin_cases v
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons (by simp [connZero]) SimpleGraph.Walk.nil⟩

/-- `P₂` returns `1` on the complete graph on two vertices: its target lies in
the span of the available vectors. -/
example : connTarget 2 ∈ connSpan 2 (by decide) (⊤ : SimpleGraph (Fin 2)) :=
  connTarget_mem_span_of_connected (n := 2) (by decide) complete_two_reachable

/-- Along a single edge the telescoping sum is the edge vector itself, so the
edge vector lies in the span. -/
example (k : Fin (2 - 1)) :
    connEdge 2 k 0 1 ∈ connSpan 2 (by decide) (⊤ : SimpleGraph (Fin 2)) :=
  connDiff_mem_span (n := 2) (k := k) 0 1
    (SimpleGraph.Walk.cons (by simp) SimpleGraph.Walk.nil)

/-- Two vertices form one block, in which the target is the free vector minus
the difference of vertex `1` and vertex `2`. -/
example : connTarget 2 =
    connFree 2 (by decide) 0 -
      (connBasisVec 2 (connOne 2 (by decide)) 0 - connBasisVec 2 (connK 2 0) 0) := by
  rw [connTarget_eq_sum_free_sub]
  funext x
  rw [Finset.sum_apply, Fin.sum_univ_one]

/-- The source vertex of the reachability hypothesis is `0 : Fin n`. -/
example : connZero 2 (by decide) = 0 := rfl
