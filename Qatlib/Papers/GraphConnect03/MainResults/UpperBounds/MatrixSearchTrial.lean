/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.MatrixMarking
public import Qatlib.Papers.ChemDynamics08.MainResults.Preparation

/-!
# The adjacency-matrix DFS trial on the actual search row

[DurrMhallaLei2003], Algorithm 1, pp. 3–4, searches n possible neighbors of the
current stack vertex. Keeping the row in a basis register identifies each
prepared amplitude-amplification trial with a word for the full matrix
oracle. The eligibility test depends on the current visited set.
-/

public section
set_option autoImplicit false

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.ChemDynamics08.MainResults.Preparation
open Qatlib.Papers.GraphConnect03.MainResults.Defs
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
open Qatlib.Concepts.QueryModelSpace.SpaceTransport

namespace Qatlib.Papers.GraphConnect03.MainResults.UpperBounds

/-- A diagonal phase acts on the column register while the row remains fixed. -/
private theorem phase_on_row {n : ℕ} (f : Vertex n × Vertex n → Bool) (u : Vertex n)
    (ψ : QState (Vertex n)) :
    ApplyGate (PhaseOracle f) (TensorState (Ket u) ψ) =
      TensorState (Ket u) (ApplyGate (PhaseOracle (fun v => f (u,v))) ψ) := by
  funext p
  rcases p with ⟨a,v⟩
  simp only [applyGate_phaseOracle, TensorState, Qatlib.Foundations.PureStateMath.Ket]
  by_cases h : a = u
  · subst a
    simp
  · simp [h]

/-- Lifting the known gates preserves the selected row across the entire query word. -/
private theorem row_phase_run {n : ℕ} (f : Vertex n × Vertex n → Bool) (u : Vertex n)
    (C : Circuit (Vertex n)) (ψ : QState (Vertex n)) :
    Run (PhaseOracle f) (LiftCircuitRight (Vertex n) (Vertex n) C) (TensorState (Ket u) ψ) =
      TensorState (Ket u) (Run (PhaseOracle (fun v => f (u,v))) C ψ) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | gate G =>
      simp only [liftCircuitRight_gate,run_gate,applyGate_tensorGate,applyGate_one,ih]
    | query =>
      simp only [liftCircuitRight_query,run_query,phase_on_row,ih]

/-- The selected phase reflection agrees entry by entry with the prepared search mark. -/
private theorem prepared_dfs_mark {n : ℕ} (M : UndirectedMatrix n) (u : Vertex n)
    (st : DFSState n) :
    PhaseOracle (fun v => dfsMatrixMark M u st (u,v)) =
      preparedMark (neighborMarks (fun j => if M.adj u j then some j else none) st) := by
  ext i j
  simp only [preparedMark, PhaseOracle, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Projector, Matrix.diagonal_apply]
  by_cases h : i=j
  · subst j
    by_cases hm : dfsMatrixMark M u st (u,i)=true
    · have := (dfs_matrix_mark_on_row_iff M u i st).mp hm
      norm_num [hm,this]
    · have hn := mt (dfs_matrix_mark_on_row_iff M u i st).mpr hm
      simp [Bool.eq_false_iff.mpr hm,hn]
  · simp [h]

/-- Every search power from the random window runs on a row of width n while querying
the full adjacency matrix. The raw trial state is exactly the prepared-search state
on that row, and its marking cost is the actual number of amplification iterations. -/
theorem native_matrix_search_trial {n : ℕ} (M : UndirectedMatrix n) (u j₀ : Vertex n)
    (st : DFSState n) (A : Matrix (Vertex n) (Vertex n) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Vertex n) ℂ) (k : ℕ) :
    let C := preparedAACircuit A j₀ k
    let row := LiftCircuitRight (Vertex n) (Vertex n) C
    let word := enableBitQueries (dfsMatrixEnable u st) (LiftCircuit row)
    let S := neighborMarks (fun j => if M.adj u j then some j else none) st
    IsUnitaryCircuit word ∧ QueryCount word = k ∧
      Run (BitOracleOn (fun p : (Vertex n × Vertex n) × Bool => M.adj p.1.1 p.1.2)) word
        (TensorState (TensorState (TensorState (Ket u) (Ket j₀)) Minus) Plus) =
      TensorState (TensorState (TensorState (Ket u)
        (Run (preparedMark S) C (Ket j₀))) Minus) Plus := by
  dsimp only
  let S := neighborMarks (fun j => if M.adj u j then some j else none) st
  let C := preparedAACircuit A j₀ k
  have htrial := prepared_aa_actual_circuit A j₀ S k hA
  have hlift := isUnitaryCircuit_liftCircuitRight (Vertex n) (Vertex n) htrial.1
  obtain ⟨leg,cost,run⟩ := dfs_matrix_marking_word M u st _ hlift (TensorState (Ket u) (Ket j₀))
  refine ⟨leg, cost.trans ((queryCount_liftCircuitRight _ _ C).trans htrial.2.1), ?_⟩
  rw [row_phase_run, prepared_dfs_mark] at run
  exact run

end Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
