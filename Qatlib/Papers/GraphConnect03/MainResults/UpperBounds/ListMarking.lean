/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Flows.GraphConnect.AccessClock.ListOracle
public import Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.QuantumNeighborSearch
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefinedDefs

/-!
# List-oracle access in depth-first connectivity search

In [DurrMhallaLei2003], Section 2, Algorithm 1 searches the row of the stack top for
a neighbor outside the visited set. The fixed-out-degree list instance obeys the
distinct-neighbor promise of Eq. (1). A prepared amplification trial, verification of
a measured port, and the final neighbor read all use the original list oracle.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefined
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GraphConnect03.MainResults.Defs
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
open Qatlib.Concepts.GraphConnect.AccessClock

namespace Qatlib.Papers.GraphConnect03.MainResults.UpperBounds

variable {n k : ℕ}

/-- The full list oracle encodes the neighbor of every valid row and port. -/
def encodedList (L : ListInstance n k) (u : Vertex n) (i : Fin k) : Fin (n + 1) :=
  encodeNeighbor (some (L.nbr u i))

/-- A returned neighbor is marked if it is outside the current visited set. -/
def unvisitedLabel (st : DFSState n) : Fin k → Fin (n + 1) → Bool :=
  acceptNeighbor fun _ v => decide (v ∉ st.visited)

/-- The coherent predicate equals the marked-port model used by the traversal law. -/
theorem encoded_list_marks (L : ListInstance n k) (st : DFSState n) (u : Vertex n) :
    (fun i => unvisitedLabel st i (encodedList L u i)) =
      fun i => decide (i ∈ neighborMarks (fun j => some (L.nbr u j)) st) := by
  funext i
  simp [encodedList, unvisitedLabel, neighborMarks]

/-- At each fixed source trial depth, the actual list-oracle word reproduces all port
measurement probabilities of the prepared trial and has twice its logical query count. -/
theorem list_neighbor_trial_measures (L : ListInstance n k) (hk : 0 < k)
    (st : DFSState n) (u : Vertex n) (depth : ℕ) (ports : Finset (Fin k)) :
    let j₀ : Fin k := ⟨0, hk⟩
    let c := preparedAACircuit (QFTMatrix k) j₀ depth
    let word := listSearchWord (R := Vertex n) (unvisitedLabel st) (LiftCircuit c)
    let state := Run (listOracle (encodedList L)) word (listRowState u (TensorState (Ket j₀) Minus))
    let S := neighborMarks (fun i => some (L.nbr u i)) st
    QueryCount word = 2 * depth ∧
      MeasureProb state ((Finset.univ ×ˢ (ports ×ˢ Finset.univ)) ×ˢ Finset.univ) =
        MeasureProb (Run (preparedMark S) c (Ket j₀)) ports := by
  dsimp only
  obtain ⟨hcount, hmeasure⟩ := list_phase_word_measures (encodedList L) (unvisitedLabel st) u
    (preparedAACircuit (QFTMatrix k) ⟨0, hk⟩ depth) (Ket ⟨0, hk⟩) ports
  rw [encoded_list_marks, ← nextMultiSearch_mark_eq_phaseOracle] at hmeasure
  exact ⟨hcount.trans (congrArg (2 * ·)
    (prepared_aa_actual_circuit (QFTMatrix k) ⟨0, hk⟩
      (neighborMarks (fun i => some (L.nbr u i)) st) depth (qftMatrix_unitary hk)).2.1), hmeasure⟩

/-- Verification writes exactly the port's membership bit and pays two list queries,
including the call that restores the label register. -/
theorem list_neighbor_verifies (L : ListInstance n k) (st : DFSState n)
    (u : Vertex n) (i : Fin k) :
    let word := listMarkWord (R := Vertex n) (unvisitedLabel st)
    let S := neighborMarks (fun j => some (L.nbr u j)) st
    QueryCount word = 2 ∧
      Run (listOracle (encodedList L)) word (listRowState u (Ket (i, false))) =
        listRowState u (Ket (i, decide (i ∈ S))) := by
  refine ⟨(list_mark_word_resources (R := Vertex n) (unvisitedLabel st)).1, ?_⟩
  rw [list_mark_word_verify]
  exact congrArg (fun f : Fin k → Bool => listRowState u (Ket (i, f i))) (encoded_list_marks L st u)

/-- Use the prepared row-search law and run the real final neighbor lookup on success.
The empty stack returns without querying the graph. -/
noncomputable def listNeighborLaw (L : ListInstance n k) (hk : 0 < k)
    (l reps : ℕ) (st : DFSState n) : CostedLaw (Option (Vertex n)) :=
  match st.stack with
  | [] => ret none
  | u :: _ =>
    (listOutputLaw (encodedList L) u
      (rowSearch hk (neighborMarks (fun i => some (L.nbr u i)) st) l reps)).map
      (fun out => (out.1.bind decodeNeighbor, out.2))

/-- The physical readout and doubled marking queries agree with the depth-first selector's
chance and cost law, including the extra single query only when a port is returned. -/
theorem list_neighbor_law_eq (L : ListInstance n k) (hk : 0 < k)
    (l reps : ℕ) (st : DFSState n) :
    listNeighborLaw L hk l reps st =
      quantumNeighbor hk (fun u i => some (L.nbr u i)) l reps 2 1 st := by
  cases hstack : st.stack with
  | nil => simp only [listNeighborLaw, quantumNeighbor, hstack]
  | cons u us =>
    simp only [listNeighborLaw, quantumNeighbor, hstack, list_output_law_eq, PMF.map_comp]
    congr 1
    funext out
    rcases out with ⟨candidate, cost⟩
    cases candidate <;> simp [encodedList]

/-- Substituting the actual list selector into the traversal preserves its success and
its pointwise charged query bound. -/
theorem list_dfs_readout_and_queries (L : ListInstance n k) (hk : 0 < k)
    (root : Vertex n) (reps : ℕ) :
    ∃ l : ℕ, (qSearchWindow l : ℝ) ≤ (12 / 5) * Real.sqrt k ∧
      let run := randomizedDFS (listNeighborLaw L hk l reps) (2 * n) (initState root)
      event run (fun out => ¬ ∀ v, v ∈ out.1.visited ↔ L.Reach root v) ≤
        ((2 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 / 4) ^ reps ∧
      BoundedBy run (2 * n * (2 * (reps * (2 + qSearchWindow l)) + 1)) := by
  obtain ⟨l, hl, hr⟩ := list_quantum_dfs L hk root reps
  refine ⟨l, hl, ?_⟩
  have hs : listNeighborLaw L hk l reps =
      quantumNeighbor hk (fun u i => some (L.nbr u i)) l reps 2 1 :=
    funext (list_neighbor_law_eq L hk l reps)
  simpa only [hs] using hr

end Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
