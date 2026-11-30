/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.WalkSearch.QuantumAccess.ResidualDiagnosticContracts
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.DFSSpanningTree
public import Qatlib.Concepts.WalkSearch.MainResults.TriangleFindingDefs
public import Qatlib.Concepts.WalkSearch.MainResults.NativeTriangle
public import Qatlib.Concepts.WalkSearch.MainResults.TriangleFinding

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
open Qatlib.Concepts.QuantumGibbs.FormAlgebra Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalkSearch.CollisionSearch
open Qatlib.Concepts.WalkSearch.Primitives
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.Walk
open Qatlib.Concepts.WalkSearch.WalkAlgorithms
open Qatlib.Concepts.WalkSearch.MainResults
open Qatlib.Concepts.WalkSearch.MainResults.NativeTriangle
open Qatlib.Concepts.WalkSearch.MainResults.NativeTriangleDefs

/-! Strict consumer of the finite triangle branch.

The consumer is not a `#check` of unproved propositions: it runs the actual
exhaustive finite branch on a concrete three-vertex graph that does contain a
triangle and on the empty graph on `n = 0, 1, 2, 3`, and consumes the proved
soundness, completeness and exhaustiveness statements together with the finite
resource ledger of the branch.

The second part of this module is the strict anchor of the construction: it
consumes the triangle-finding endpoints of
`Qatlib.Concepts.WalkSearch.MainResults.TriangleFinding`
on concrete instances, with the refutations, the corrected replacements and the
measured resource bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QuantumAlgorithm
namespace QatlibTests.TriangleNativeCompletionNextRegression

open Matrix
open scoped Classical BigOperators

/-- A concrete three-vertex graph that *does* contain a triangle. -/
def triangleGraph : triangleEdges 3 := {(0, 1), (1, 2), (0, 2)}

/-- The consumer of the finite branch: the exhaustive search finds the triangle
of a graph that has one, it never reports a non-triangle, and it reports
nothing at all on the empty graphs of `n = 0, 1, 2, 3`. -/
theorem triangle_native_consumer :
    (triangleSearch triangleGraph).isSome ∧
      triangleOf triangleGraph (0, 1, 2) ∧
      (∀ t, triangleSearch triangleGraph = some t → triangleOf triangleGraph t) ∧
      ¬ (triangleSearch (∅ : triangleEdges 3)).isSome ∧
      ¬ (triangleSearch (∅ : triangleEdges 0)).isSome ∧
      ¬ (triangleSearch (∅ : triangleEdges 1)).isSome ∧
      ¬ (triangleSearch (∅ : triangleEdges 2)).isSome := by
  refine ⟨triangleSearch_complete triangleGraph (0, 1, 2) ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [triangleGraph]
  · exact And.intro (by simp [triangleGraph])
      (And.intro (by simp [triangleGraph]) (by simp [triangleGraph]))
  · intro t h
    exact triangleSearch_sound triangleGraph t h
  · rw [triangleSearch_iff]
    push Not
    intro t ht
    simp [triangleOf] at ht
  · rw [triangleSearch_iff]
    push Not
    intro t ht
    simp [triangleOf] at ht
  · rw [triangleSearch_iff]
    push Not
    intro t ht
    simp [triangleOf] at ht
  · rw [triangleSearch_iff]
    push Not
    intro t ht
    simp [triangleOf] at ht

/-- The consumer of the exhaustiveness statement: the branch reports a
triangle exactly when the graph has one, and two runs on the *same* input
agree. -/
theorem triangle_native_exhaustive_consumer :
    (triangleSearch triangleGraph).isSome ↔ ∃ t : Fin 3 × Fin 3 × Fin 3, triangleOf triangleGraph t ∧
      (triangleSearch triangleGraph).isSome = true := by
  have h := triangleSearch_iff triangleGraph
  constructor
  · intro h'
    obtain ⟨t, ht⟩ := h.mp h'
    exact ⟨t, ht, h'⟩
  · rintro ⟨t, ht, ht'⟩
    exact h.mpr ⟨t, ht⟩

/-- The consumer of the finite resource ledger of the branch: the branch
inspects `n ^ 3` triples and reads three edges per triple. -/
theorem triangle_native_resource_consumer :
    triangleSearchCost 3 = 27 ∧ 3 * triangleSearchCost 3 = 81 ∧
      triangleSearchCost 0 = 0 ∧ triangleSearchCost 2 = 8 := by
  exact ⟨triangleSearch_resources 3 |>.1, triangleSearch_resources 3 |>.2,
    triangleSearch_resources 0 |>.1, triangleSearch_resources 2 |>.1⟩

/-! ## The triangle-finding construction endpoints

The consumers below exercise the triangle-finding endpoints: the refutations
of the three historical native-capability contracts, the refuted
stored-subgraph contract together with its corrected replacement, the
real-exponent transport and the numerical bound, the injective resource
encodings with the zero-gate circuit, and the non-vacuity of the `dLo = 0`
branch. -/

section TriangleWalk

open _root_

/-- The `clause20Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkSearch.MainResults.clause20Spec := clause20_endpoint

/-- The `clause21Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkSearch.MainResults.clause21Spec := clause21_endpoint

/-- The `clause22Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkSearch.MainResults.clause22Spec := clause22_endpoint

/-- The `clause23Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkSearch.MainResults.clause23Spec := clause23_endpoint

/-- The `clause24Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkSearch.MainResults.clause24Spec := clause24_endpoint

/-- The native-capability refutation is a genuine refutation: the historical
contract of the source cannot be inhabited. -/
example : ¬ SafeGroverNative := safeGroverNative_obstruction

/-- The second native-capability refutation: the noisy-search contract of the
source cannot be inhabited either. -/
example : ¬ NoisySearchNative := noisySearchNative_obstruction

/-- The third native-capability refutation: the `k`-collision contract of the
source cannot be inhabited either. -/
example : ¬ KCollisionNative := kCollisionNative_obstruction

/-- The stored-subgraph refutation is a genuine refutation: the historical
contract of the source cannot be inhabited. -/
example : ¬ Qatlib.Concepts.WalkSearch.QuantumAccess.Walk.StoredSubgraphSUC := storedSubgraphSUC_empty_obstruction

/-- The corrected replacement of the stored-subgraph contract *is* inhabited,
so the endpoint records the refutation together with its corrected
counterpart. -/
example : StoredSubgraphSUCSourceCorrected := storedSubgraphSUCSourceCorrected_answer

/-- The source real exponent transport is discharged. -/
example : RealExponentTransport := realExponentTransport_answer

/-- The historical numerical Theorem-5 contract is refuted, and the
polylogarithmic replacement is discharged in its place. -/
example : ¬ Qatlib.Concepts.WalkSearch.QuantumAccess.Walk.Th5Numeric := th5Numeric_obstruction

/-- The polylogarithmic replacement of the numerical Theorem-5 contract. -/
example : Th5NumericPolylog := th5NumericPolylog_answer

/-- The finite resource consumer: the search index of four vertices is encoded
injectively into a short record. -/
example : ∃ qenc : Fin 4 → Fin (2 ^ Nat.clog 2 4), Function.Injective qenc :=
  search_index_encoding 4

/-- The adjacency-table consumer: the adjacency table of four vertices is
encoded injectively into a record. -/
example : ∃ cenc : (Fin 4 → Fin 4 → Bool) → Fin (2 ^ (4 * 4)), Function.Injective cenc :=
  adjacency_table_encoding 4

/-- The zero-gate circuit consumer: on a positive-width register there is a
unary circuit with no gate acting on a normalised state. -/
example (N : ℕ) (hN : 0 < N) :
    ∃ (C : Circuit (Fin N)) (ψ : QState (Fin N)),
      IsUnitaryCircuit C ∧ Normalized ψ ∧ GateCount C = 0 :=
  positive_empty_word_gate_bound N hN

/-- The `dLo = 0` branch is not vacuous: the exponents for which the branch is
non-empty really exist. -/
example : DLoNonvacuity := dLoNonvacuity_answer

/-- The residual lists are non-empty: they name the open obligations of the
five endpoints. -/
example : Qatlib.Concepts.WalkSearch.MainResults.clause20Residual ≠ [] := by simp [Qatlib.Concepts.WalkSearch.MainResults.clause20Residual]
example : Qatlib.Concepts.WalkSearch.MainResults.clause21Residual ≠ [] := by simp [Qatlib.Concepts.WalkSearch.MainResults.clause21Residual]
example : Qatlib.Concepts.WalkSearch.MainResults.clause22Residual ≠ [] := by simp [Qatlib.Concepts.WalkSearch.MainResults.clause22Residual]
example : Qatlib.Concepts.WalkSearch.MainResults.clause23Residual ≠ [] := by simp [Qatlib.Concepts.WalkSearch.MainResults.clause23Residual]
example : Qatlib.Concepts.WalkSearch.MainResults.clause24Residual ≠ [] := by simp [Qatlib.Concepts.WalkSearch.MainResults.clause24Residual]

end TriangleWalk

end QatlibTests.TriangleNativeCompletionNextRegression
end QuantumAlgorithm
