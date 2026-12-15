/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.QueryModelSpace.SpaceTransport.EnabledBitQuery
public import Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.QuantumNeighborSearch

@[expose] public section

/-!
# Native matrix marking in depth-first search

[DurrMhallaLei2003], Section 2, Algorithm 1 ([arXiv:quant-ph/0303169v3](https://arxiv.org/abs/quant-ph/0303169v3)),
searches the current row for an unvisited neighbor. The row and the visited set
are known. The only black-box access is to the actual Boolean adjacency matrix
on ordered pairs of vertices. On the chosen row the implemented predicate selects
the same vertices as the verified DFS neighbor-search model.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Papers.GraphConnect03.MainResults.Defs
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
open Qatlib.Concepts.QueryModelSpace.SpaceTransport

namespace Qatlib.Papers.GraphConnect03.MainResults.UpperBounds

/-- An address is eligible when it lies in the current row and its column is unvisited. -/
def dfsMatrixEnable {n : ℕ} (u : Vertex n) (st : DFSState n) (p : Vertex n × Vertex n) : Bool :=
  decide (p.1 = u ∧ p.2 ∉ st.visited)

/-- The selector searches for actual outgoing neighbors of the current vertex that have
not yet been visited. Other rows are disabled. -/
def dfsMatrixMark {n : ℕ} (M : UndirectedMatrix n) (u : Vertex n) (st : DFSState n)
    (p : Vertex n × Vertex n) : Bool :=
  dfsMatrixEnable u st p && M.adj p.1 p.2

/-- The native mark on the chosen row agrees with the DFS search's logical marked set. -/
theorem dfs_matrix_mark_on_row_iff {n : ℕ} (M : UndirectedMatrix n) (u v : Vertex n)
    (st : DFSState n) :
    dfsMatrixMark M u st (u, v) = true ↔
      v ∈ neighborMarks (fun j => if M.adj u j then some j else none) st := by
  classical
  cases h : M.adj u v <;> simp [dfsMatrixMark, dfsMatrixEnable, neighborMarks, h]

/-- Run a phase-marking word for the DFS step using exactly one full matrix query
per logical marking call. Both answer registers are returned unchanged. -/
theorem dfs_matrix_marking_word {n : ℕ} (M : UndirectedMatrix n) (u : Vertex n)
    (st : DFSState n) (C : Circuit (Vertex n × Vertex n)) (hC : IsUnitaryCircuit C)
    (ψ : QState (Vertex n × Vertex n)) :
    let word := enableBitQueries (dfsMatrixEnable u st) (LiftCircuit C)
    IsUnitaryCircuit word ∧ QueryCount word = QueryCount C ∧
      Run (BitOracleOn (fun p : (Vertex n × Vertex n) × Bool => M.adj p.1.1 p.1.2)) word
        (TensorState (TensorState ψ Minus) Plus) =
      TensorState (TensorState (Run (PhaseOracle (dfsMatrixMark M u st)) C ψ) Minus) Plus := by
  dsimp only
  exact ⟨isUnitaryCircuit_enableBitQueries _ hC.lift,
    (queryCount_enableBitQueries _ _).trans (queryCount_liftCircuit C),
    run_enablePhaseQueries _ (fun p => M.adj p.1 p.2) C ψ⟩

end Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
