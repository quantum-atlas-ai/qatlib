/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.MUBCompletion26.Completion.MUB6A119Data
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.MbqcCausalGraphDefs
public import Qatlib.Concepts.MbqcFlow.PreEntanglement
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.MbqcCausalGraph

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BlockEncoding
open Qatlib.Papers.MUBCompletion26.Completion
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ClusterPatterns.WireComposition
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.MbqcFlow.PreEntanglement

/-!
# Regression consumers for the pre-entangled flow instrument

All statements run or compute on the already-constructed objects, receive no
external answers, and use no `#check`:

* **Decider bridge**: the decider `mbqcFlowDecide` and the computable search
  `mbqcFlowSearch` succeed together on graph A (which has a causal flow) via
  `flowDecide_isSome_iff_search_isSome`, and fail together on graph B
  (gflow only); the sound transfer in the gflow direction yields a
  generalized-flow witness on graph B's actual hit.
* **Exchange algebra**: on a singleton edge list `czProd` is exactly the
  corresponding `networkCzGate`; on the triangle graph the due/early edge
  split reconciles numerically (1 + 2 = 3 CZ gates).
* **Past dependence**: `flowCorrection_congrOnDomain` and
  `interleavedGateGo_pastDependence` run on the concrete "read only vertex
  0's record" correction function of the two-vertex wire.
* **Resource ledger**: itemized values for graph A (1 pre-entangling CZ,
  1 measurement, 1 feedback/communication bit) and graph B (3 CZ gates,
  2 measurements, 2 feedback/communication bits); graph A's measurement count
  and execution-sequence length are reconciled via `flowRunLedger_measureCount_eq`.
* **External interface**: `flow_decision_and_preentangled_execution` instantiated as a whole sentence at the
  concrete parameters of graph A (including the sixth conjunct:
  flow→strong determinism for the wire instance).
* **Strong determinism instance**: `teleWire_flow_determinism` on the wire
  graph instantiated at the zero angle (witnessing `MbqcHasFlow` and
  `MbqcStronglyDeterministic` simultaneously), with the branch closed form
  `teleWire_branch_eq` made concrete at ρ = 1.
-/

namespace Tests.PreentangledFlowInstrumentRegression


open scoped ComplexOrder

set_option autoImplicit false

/-! ## Decider bridge -/

/-- Graph A: the published decider succeeds via the bridge theorem (the search side is supplied by the existing `clause1SearchFlowA`). -/
theorem deciderBridge_flowA :
    (mbqcFlowDecide Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA).isSome = true :=
  (flowDecide_isSome_iff_search_isSome Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA).mpr
    Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1SearchFlowA

/-- Graph B: the published decider and the computable search fail together via the bridge theorem (graph B has gflow only). -/
theorem deciderBridge_flowB_none :
    (mbqcFlowDecide Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB).isSome = false := by
  cases h : (mbqcFlowDecide Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB).isSome with
  | false => rfl
  | true =>
      exact absurd
        ((flowDecide_isSome_iff_search_isSome Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB).mp h)
        (by rw [Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1SearchFlowB_none]; simp)

/-- Graph B, gflow direction: the sound transfer yields a generalized-flow witness on the actual hit `clause1SearchGFlowB`. -/
theorem gflowSound_transferB :
    MbqcHasGFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB (fun _ => MbqcPlane.XY) :=
  gflowSearch_sound_transfer Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB (fun _ => MbqcPlane.XY)
    (by rw [Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1SearchGFlowB])

/-! ## Exchange algebra -/

/-- On a singleton edge list the edge CZ product is exactly the CZ gate of that edge (no extra factors). -/
theorem czProd_singleton_wire :
    czProd ([( (0 : Fin 2), 1)] : List (Fin 2 × Fin 2)) = networkCzGate 0 1 := by
  simp [czProd]

/-- The due/early edge split on the triangle graph (graph B): 1 due edge (`0 — 2`, both endpoints measured)
plus 2 early edges (edges touching the output `1`) equals exactly 3 pre-entangling CZ gates. -/
theorem dueEarly_triangle :
    (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly.edges.toList.filter fun e =>
        e.1 ∈ mbqcExecOrder Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB (fun _ => (0 : Fin 3)) ∧
          e.2 ∈ mbqcExecOrder Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB (fun _ => (0 : Fin 3))).length
      + (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly.edges.toList.filter fun e =>
          !(e.1 ∈ mbqcExecOrder Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB (fun _ => (0 : Fin 3)) ∧
              e.2 ∈ mbqcExecOrder Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB (fun _ => (0 : Fin 3)))).length
      = 3 := by
  rw [flowRunLedger_dueEarly_split Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB (fun _ => (0 : Fin 3))
    (fun v => if v = 0 ∨ v = 2 then some 1 else none)]
  rfl

/-! ## Past dependence -/

/-- The flow of the wire graph: vertex 0 has correction successor 1, and vertex 1 is an output with no correction. -/
def regWireFlow : Fin 2 → Option (Fin 2) :=
  fun v => if v = 0 then some 1 else none

/-- The concrete correction function of the wire graph: a Z-type correction is applied only at vertex 0, reading only `σ 0`. -/
noncomputable def regWireCorr : (Fin 2 → Bool) → Fin 2 → Operator 2 :=
  fun σ _ => if σ 0 then Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12PauliZ else Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12Identity

/-- Flow corrections read records only on the flow domain: if `s` and `s'` agree at vertex 0, the per-wire corrections agree completely. -/
theorem flowCorrection_congr_wire (s s' : Fin 2 → Bool) (h : s 0 = s' 0) :
    flowCorrection Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow regWireFlow s
      = flowCorrection Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow regWireFlow s' :=
  flowCorrection_congrOnDomain Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow regWireFlow s s' fun v hv => by
    fin_cases v
    · exact h
    · simp [regWireFlow] at hv

/-- A past-dependence instance for the sequential fold: the folded gates over the execution sequence `[0]` read only vertex 0's record. -/
theorem pastDependence_wire (s s' : Fin 2 → Bool) (h : s 0 = s' 0)
    (acc : Operator (2 ^ 2)) :
    interleavedGateGo (fun _ => MbqcPlane.XY) (fun _ => 0) regWireCorr s [(0 : Fin 2)] [] acc
      = interleavedGateGo (fun _ => MbqcPlane.XY) (fun _ => 0) regWireCorr s'
          [(0 : Fin 2)] [] acc :=
  interleavedGateGo_pastDependence (fun _ => MbqcPlane.XY) (fun _ => 0) regWireCorr s s'
    [(0 : Fin 2)]
    (fun σ σ' _ hag => by
      have h0 : σ 0 = σ' 0 := hag 0 (by simp)
      simp only [regWireCorr, h0])
    [(0 : Fin 2)] [] acc (fun _ hw => hw)
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact h)

/-! ## Resource ledger -/

/-- Itemized ledger values for graph A: 1 pre-entangling CZ, 1 measurement, 1 feedback bit = 1 communication bit. -/
theorem ledger_wire :
    (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA regWireFlow).preEntangleCz = 1
      ∧ (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA regWireFlow).measureCount = 1
      ∧ (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA regWireFlow).feedbackBits = 1
      ∧ (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA regWireFlow).commBits = 1 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  decide

/-- Itemized ledger values for graph B: 3 pre-entangling CZ gates, 2 measurements, 2 feedback bits = 2 communication bits. -/
theorem ledger_triangle :
    (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB
        (fun v => if v = 0 ∨ v = 2 then some 1 else none)).preEntangleCz = 3
      ∧ (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB
          (fun v => if v = 0 ∨ v = 2 then some 1 else none)).measureCount = 2
      ∧ (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB
          (fun v => if v = 0 ∨ v = 2 then some 1 else none)).feedbackBits = 2
      ∧ (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB
          (fun v => if v = 0 ∨ v = 2 then some 1 else none)).commBits = 2 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  decide

/-- Reconciliation of graph A's measurement count with the execution-sequence length (an instantiation at a concrete execution order). -/
theorem ledger_wire_execLength :
    (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA regWireFlow).measureCount
      = (mbqcExecOrder Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2))).length :=
  flowRunLedger_measureCount_eq Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2)) regWireFlow

/-- The execution sequence of the wire graph is the singleton list `[0]` (for any execution-order parameter) —
the entry point for the fold computations of the strong-determinism instances that follow. -/
theorem execOrder_wire :
    mbqcExecOrder Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2)) = [(0 : Fin 2)] :=
  mbqcExecOrder_singleton _ _ _ (by decide)

/-! ## External interface -/

/-- Whole-sentence instantiation of `flow_decision_and_preentangled_execution` at the concrete parameters of graph A: all six conjuncts are
available (the sixth conjunct is flow→strong determinism for the wire instance). -/
theorem preentangled_wire_contract :
    ((mbqcFlowDecide Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA).isSome = true
        ↔ (mbqcFlowSearch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA).isSome = true)
      ∧ interleavedCzGate Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2))
          (fun _ => MbqcPlane.XY) (fun _ => (0 : ℝ)) regWireCorr (fun _ => false)
          = mbqcInterleavedGate Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2)) (fun _ => MbqcPlane.XY)
              (fun _ => (0 : ℝ)) regWireCorr (fun _ => false)
            * relabelGate (bitVecEquiv 2) (czMatrix (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow).edges)
      ∧ mbqcOutputFrame Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => false)
            * interleavedCzGate Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2))
                (fun _ => MbqcPlane.XY) (fun _ => (0 : ℝ)) regWireCorr (fun _ => false)
            * mbqcInputFrame Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA
          = mbqcPatternKraus Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2))
              (fun _ => MbqcPlane.XY) (fun _ => (0 : ℝ)) regWireCorr (fun _ => false)
              (fun _ => false)
      ∧ seqPatternBranch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2))
            (fun _ => MbqcPlane.XY) (fun _ => (0 : ℝ)) regWireCorr (fun _ => false)
            (1 : Operator (2 ^ Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA.card))
          = mbqcPatternBranch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2))
              (fun _ => MbqcPlane.XY) (fun _ => (0 : ℝ)) regWireCorr (fun _ => false)
              (1 : Operator (2 ^ Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA.card))
      ∧ (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA regWireFlow).measureCount
          = (mbqcExecOrder Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2))).length
      ∧ ∀ a2 : Fin 2 → ℝ, MbqcHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow teleWireInput Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA
          ∧ MbqcStronglyDeterministic Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow teleWireInput Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA
              (fun _ => MbqcPlane.XY) a2 :=
  flow_decision_and_preentangled_execution Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (fun _ => (0 : Fin 2))
    (fun _ => MbqcPlane.XY) (fun _ => (0 : ℝ)) regWireCorr (fun _ => false)
    (fun _ => false) (1 : Operator (2 ^ Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA.card)) regWireFlow

/-! ## Strong determinism instances -/

/-- Whole instantiation of the wire instance at the zero angle: the same instance witnesses both the causal flow and strong determinism. -/
theorem strongDet_wire :
    MbqcHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow teleWireInput Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA
      ∧ MbqcStronglyDeterministic Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow teleWireInput Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA
          (fun _ => MbqcPlane.XY) (fun _ => (0 : ℝ)) :=
  teleWire_flow_determinism (fun _ => (0 : ℝ))

/-- The branch closed form made concrete at ρ = 1: for any measurement record the branch is exactly the
adjoint of the zero-angle transfer unitary (one-bit teleportation semantics). -/
theorem wireBranch_eq_concrete (s : Fin 2 → Bool) :
    mbqcPatternBranch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow teleWireInput Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA teleWireR
        (fun _ => MbqcPlane.XY) (fun _ => (0 : ℝ)) teleWireCorr s (1 : Operator 2)
      = rbWireUnitary 0 * (1 : Operator 2) * (rbWireUnitary 0).conjTranspose :=
  teleWire_branch_eq (fun _ => (0 : ℝ)) s 1


/-! ## The corrected real instrument: normalization, exchange, conditional states, and the same run -/

private def wireDensity : Operator 2 := Matrix.diagonal ![1, 0]

private theorem wireDensity_valid : IsDensityOperator wireDensity := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  · norm_num [wireDensity, Matrix.trace, Fin.sum_univ_two]

/-- The two genuine measurement outcomes each carry probability 1/2, avoiding the four-branch total-trace error of the earlier formulation. -/
example (a : Fin 2 → ℝ) (b : Bool) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (wireInstrument a) wireDensity b = 1 / 2 :=
  (wireInstrument_run a wireDensity wireDensity_valid b).1

/-- The total probability over all genuine branches is 1. -/
example (a : Fin 2 → ℝ) : ∑ b : Bool, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (wireInstrument a) wireDensity b = 1 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.sum_instrumentProb_isDensityOperator _ wireDensity_valid

/-- The genuine conditional state matches the original wire transfer unitary, with no additional trace-preservation or correctness hypotheses. -/
example (a : Fin 2 → ℝ) (b : Bool)
    (hp : 0 < Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (wireInstrument a) wireDensity b) :
    (wireInstrument a).conditionalState wireDensity b hp =
      Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (rbWireUnitary (a 0)) wireDensity :=
  wireInstrument_conditional a wireDensity wireDensity_valid b hp

/-- The new instrument agrees branch-by-branch with the existing genuine H/CZ/measurement/X gate chain. -/
example (a : Fin 2 → ℝ) (b : Bool) :
    (wireInstrument a).branch b wireDensity =
      (clusterWireInstrument (Complex.exp (-(a 0 : ℂ) * Complex.I))
        (by simp [Complex.norm_exp])).branch b wireDensity :=
  wireInstrument_eq_clusterBranch a wireDensity b

/-- The structural resource counts of the same run: CZ, measurements, feedback, and communication each equal 1. -/
example : (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA wireFlow).preEntangleCz = 1 ∧
    (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA wireFlow).measureCount = 1 ∧
    (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA wireFlow).feedbackBits = 1 ∧
    (flowRunLedger Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA wireFlow).commBits = 1 := by decide

/-- The CZ exchange consumer on the genuine record domain, comparing complete branches with identical Kraus operators. -/
example (a : Fin 2 → ℝ) (b : Bool) : wireBranchMap a b wireDensity = ∑ z : Bool,
    Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (mbqcOutputFrame Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA (wireRecord z) *
      interleavedCzGate Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA teleWireR (fun _ => MbqcPlane.XY) a
        teleWireCorr (wireRecord b) * mbqcInputFrame teleWireInput) wireDensity :=
  wireBranchMap_exchange a b wireDensity

end Tests.PreentangledFlowInstrumentRegression
