/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.QueryModelSpace.SpaceTransport.EnabledBitQuery

@[expose] public section

/-!
# Native matrix marking for layered breadth-first search

[AmbainisSpalek2006], Section 3 ([arXiv:quant-ph/0508205v2](https://arxiv.org/abs/quant-ph/0508205v2)),
uses a directed Boolean adjacency matrix. When the queue selects a vertex, the
search accepts its outgoing neighbors whose layer is still infinite. Here
`none` represents the infinite layer. The layer table and active row are known
during the search. Adjacency is accessed through the native matrix bit oracle.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryModelSpace.SpaceTransport

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs

/-- The known part of the test checks the active row and whether the destination's layer
is still infinite. -/
def layerBfsMatrixEnable {n : ℕ} (u : Fin n) (layer : Fin n → Option ℕ)
    (p : Fin n × Fin n) : Bool :=
  decide (p.1 = u ∧ layer p.2 = none)

/-- The full mark for the outgoing-neighbor test in the adjacency model. -/
def layerBfsMatrixMark {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (u : Fin n)
    (layer : Fin n → Option ℕ) (p : Fin n × Fin n) : Bool :=
  layerBfsMatrixEnable u layer p && A p.1 p.2

/-- A marked address is exactly an outgoing edge in the active row to an unassigned vertex. -/
theorem layer_bfs_matrix_mark_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (u : Fin n)
    (layer : Fin n → Option ℕ) (p : Fin n × Fin n) :
    layerBfsMatrixMark A u layer p = true ↔
      p.1 = u ∧ A u p.2 = true ∧ layer p.2 = none := by
  by_cases h : p.1 = u <;> simp [layerBfsMatrixMark, layerBfsMatrixEnable, h, and_comm]

/-- Run a layered BFS phase-marking word using one physical adjacency query per logical
marking call. Both answer registers are returned unchanged. -/
theorem layer_bfs_matrix_marking_word {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (u : Fin n)
    (layer : Fin n → Option ℕ) (C : Circuit (Fin n × Fin n)) (hC : IsUnitaryCircuit C)
    (ψ : QState (Fin n × Fin n)) :
    let word := enableBitQueries (layerBfsMatrixEnable u layer) (LiftCircuit C)
    IsUnitaryCircuit word ∧ QueryCount word = QueryCount C ∧
      Run (BitOracleOn (fun p : (Fin n × Fin n) × Bool => A p.1.1 p.1.2)) word
        (TensorState (TensorState ψ Minus) Plus) =
      TensorState (TensorState (Run (PhaseOracle (layerBfsMatrixMark A u layer)) C ψ) Minus) Plus := by
  dsimp only
  exact ⟨isUnitaryCircuit_enableBitQueries _ hC.lift,
    (queryCount_enableBitQueries _ _).trans (queryCount_liftCircuit C),
    run_enablePhaseQueries _ (fun p => A p.1 p.2) C ψ⟩

end Qatlib.Papers.QMatchingFlow05.LayerBfs
