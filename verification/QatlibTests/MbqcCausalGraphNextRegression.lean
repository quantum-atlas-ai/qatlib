/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.MbqcCausalGraphDefs
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.MbqcCausalGraph

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.ClusterPatterns.Preentangled
open Qatlib.Concepts.FiniteLocc.LOCCProgram

/-!
# Strict consumer: MBQC causal flow (computable decision engine for causal flow / generalised flow)

This file is a strict consumer that consumes the actual interface of
`Qatlib.Concepts.FiniteLocc.LOCCProgram.MbqcCausalGraph` directly:

- **Computable flow / gflow decision**: the computable finite flow/gflow decision
  procedures with their sound/complete relations; three concrete open graphs
  (with flow / gflow only / no gflow) and the XY/XZ/YZ plane decisions; corrections
  only read records earlier in the order (corrections reading future records are
  forbidden).
- **Outcome-level command exchange and bindings**: outcome-level command exchange
  (the slot-by-slot interleaved sequential program ↔ the pre-entangled program with
  all CZ gates moved earlier), the outcome-level binding between
  `LocalClusterNetwork` ↔ `GraphWord` and the forgetting-channel binding; the
  concrete instances are the **cross-step edges** and the **entangled Bell input**
  of the Bell graph word.
- **The Raussendorf–Briegel original S convention**: the wire/CNOT/Fig.2b
  two-output consumer (the Fig.2b total trace and the source's symbolic pattern).

Each contract is proved directly by an `example`, and the axiom closure is pinned
with `#print axioms`.
-/

set_option autoImplicit false

namespace Tests.MbqcCausalGraphNextRegression


/-! ## Computable flow / gflow decision -/

/-- The `CausalFlowSearchAndCorrections` contract: in the causal-flow direction soundness and completeness
hold in both directions; in the generalised-flow direction soundness holds,
completeness holds under a total-order witness for the partial order, and
unconditional completeness is refuted by a counterexample; the decision results
on the three concrete open graphs and the three planes; corrections depend only
on records of vertices earlier in the order. -/
def CausalFlowSearchAndCorrections : Prop :=
  (∀ (n : ℕ) (G : MbqcGraph n) (I O : Finset (Fin n)),
      MbqcHasFlow G I O ↔ (mbqcFlowSearch G I O).isSome = true) ∧
  (∀ (n : ℕ) (G : MbqcGraph n) (I O : Finset (Fin n)) (lam : Fin n → MbqcPlane),
      (mbqcGFlowSearch G I O lam).isSome → MbqcHasGFlow G I O lam) ∧
  (∀ (n : ℕ) (G : MbqcGraph n) (I O : Finset (Fin n)) (lam : Fin n → MbqcPlane),
      MbqcHasGFlowTotal G I O lam → (mbqcGFlowSearch G I O lam).isSome) ∧
  (¬ (∀ (n : ℕ) (G : MbqcGraph n) (I O : Finset (Fin n)) (lam : Fin n → MbqcPlane),
      MbqcHasGFlow G I O lam → (mbqcGFlowSearch G I O lam).isSome)) ∧
  MbqcHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA ∧
  (mbqcFlowSearch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA).isSome = true ∧
  MbqcHasGFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB (fun _ => MbqcPlane.XY) ∧
  (¬ MbqcHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB) ∧
  (∀ lam : Fin 2 → MbqcPlane, ¬ MbqcHasGFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphNoGFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputC Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputC lam) ∧
  (¬ MbqcHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphNoGFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputC Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputC) ∧
  ((Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12CorrectedOutput MbqcPlane.XY false = Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12CorrectedOutput MbqcPlane.XY true) ∧
    (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12CorrectedOutput MbqcPlane.XZ false = Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12CorrectedOutput MbqcPlane.XZ true) ∧
    (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12WrongCorrectedOutput MbqcPlane.XY false
      ≠ Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12WrongCorrectedOutput MbqcPlane.XY true) ∧
    (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12CorrectionType MbqcPlane.XY ≠ Qatlib.Concepts.FiniteLocc.LOCCProgram.clause12CorrectionType MbqcPlane.XZ) ∧
    (MbqcHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA ∧
      (mbqcFlowCheck Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1FlowA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1RankA = true) ∧
      ¬ MbqcHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphNoGFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputC Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputC)) ∧
  (∀ (n : ℕ) {G : MbqcGraph n} {I O : Finset (Fin n)} {f : Fin n → Option (Fin n)}
      {r : Fin n → Fin n},
      mbqcFlowCheck G I O f r →
        MbqcCausalCorrection (mbqcRankPrec r) (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1FlowCorrection f O))

/-- The `CausalFlowSearchAndCorrections` contract is given by `g1_complete` together with the causality theorem for corrections. -/
example : CausalFlowSearchAndCorrections := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := clause1_complete
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  intro n G I O f r hcheck
  exact Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1FlowCorrection_causal hcheck

/-- The `PreentanglementProgramGateCharge` (unified charging contract): the total gate count
recorded by the charge **equals** the gate count of the actual program leaf; the
message bit count **equals** the actual measurement count and also **equals** the
wire step count on the cluster-network side; the pre-entanglement CZ count
**equals** the total length `L` of the cluster instruction word; command exchange
(pre-entangled ↔ slot-by-slot interleaved) **does not change** the charge; and the
pre-entangled program has already applied all `2L` preparation gates **before the
first measurement**. -/
def PreentanglementProgramGateCharge : Prop :=
  (∀ (n L : ℕ) (gs : GraphWord n L) (h : GraphHistory gs),
    (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13GraphCharge gs h).totalGates = (graphProgramLeaf true gs h).gates) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L) (h : GraphHistory gs),
    (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13GraphCharge gs h).messages = (graphProgramLeaf true gs h).measurements) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L) (h : GraphHistory gs),
    (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13GraphCharge gs h).messages = (networkCounts (List.ofFn gs)).1) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L) (h : GraphHistory gs),
    (graphProgramLeaf false gs h).gates = (graphProgramLeaf true gs h).gates) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L) (_h : GraphHistory gs),
    (∃ t : Fin L, graphWireAt gs t = true) →
      Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13GatesBeforeFirstMeasure (graphProgram true gs) = 2 * L + 2)

example : PreentanglementProgramGateCharge := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n L gs h
    exact Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13Charge_total_eq_gates gs h
  · intro n L gs h
    exact Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13Charge_messages_eq_measurements gs h
  · intro n L gs h
    exact (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13UnifiedCharge gs h).1
  · intro n L gs h
    exact Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13CommandExchangeCharge_eq gs h
  · intro n L gs _h hw
    exact Qatlib.Concepts.FiniteLocc.LOCCProgram.clause13PreEntangledResourcesBeforeFirstMeasure gs _h hw

#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1_complete
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.mbqcHasFlow_iff_search
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.mbqcGFlowSearch_not_complete
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1FlowCorrection_causal
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.mbqcOddBitset_iff

/-! ## Outcome-level command exchange and the `LocalClusterNetwork` ↔ `GraphWord` binding -/

/-- The `PreentangledBranchEquivalence` contract: before and after the true retiming (all CZ gates moved
before the first measurement), the graph program gives the same branches and
reference channels at the **outcome level**; the graph program's actual branch
differs from the actual branch of the `LocalClusterNetwork` sequential instrument
on the induced history labels only by an **exact** global factor
`(2:ℂ)^(2·(CZ count))`; the forgetting channels of the two give the same operator;
and a concrete instance of a **cross-step edge** (the Bell graph word) together
with an **entangled Bell input** is provided. -/
def PreentangledBranchEquivalence : Prop :=
  (∀ (n L : ℕ) (gs : GraphWord n L), networkLegal (List.ofFn gs) →
    ∀ (h : GraphHistory gs) (ρ : Operator (2^n)),
      graphActualBranch false gs h ρ = graphActualBranch true gs h ρ) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L), networkLegal (List.ofFn gs) →
    ∀ (h : GraphHistory gs) (R : ℕ) (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ),
      graphActualReference false gs h R X = graphActualReference true gs h R X) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L) (hlegal : networkLegal (List.ofFn gs))
    (h : GraphHistory gs) (ρ : Operator (2^n)),
      graphActualBranch true gs h ρ
        = (2:ℂ)^(2 * (networkCounts (List.ofFn gs)).2) •
          (networkHistoryInstrument (List.ofFn gs) hlegal).branch (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2ClusterLabelCast gs h) ρ) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L) (hlegal : networkLegal (List.ofFn gs))
    (ρ : Operator (2^n)),
      (networkHistoryInstrument (List.ofFn gs) hlegal).forget.map ρ
        = ∑ h : GraphHistory gs, graphActualBranch true gs h ρ) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L),
    graphWireCount gs = (networkCounts (List.ofFn gs)).1) ∧
  (∀ (n L : ℕ) (gs : GraphWord n L),
    (networkCounts (List.ofFn gs)).1 + (networkCounts (List.ofFn gs)).2 = L) ∧
  networkLegal (List.ofFn graphBellWord) ∧
  networkCounts (List.ofFn graphBellWord) = (2, 1) ∧
  graphEdgeEndpoints graphBellWord 1 = (2, 1) ∧
  (∀ h : GraphHistory graphBellWord,
    graphActualBranch false graphBellWord h graphBellInput
      = graphActualBranch true graphBellWord h graphBellInput) ∧
  (∀ h : GraphHistory graphBellWord,
    graphActualBranch true graphBellWord h graphBellInput
      = (2:ℂ)^2 • (networkHistoryInstrument (List.ofFn graphBellWord) graphBellWord_legal).branch
          (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2ClusterLabelCast graphBellWord h) graphBellInput) ∧
  (∑ h : GraphHistory graphBellWord, graphActualBranch true graphBellWord h graphBellInput)
    = graphBellOutput

/-- The `PreentangledBranchEquivalence` contract is given by `g2_complete`. -/
example : PreentangledBranchEquivalence := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := clause2_complete
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **A concrete instance of a cross-step edge**: the CZ slot of the Bell graph
word connects the logical wire that is only placed at physical position `2` at
step 0 with the logical wire that never moves (physical position `1`) — the two
endpoints come from different steps. -/
example : graphEdgeEndpoints graphBellWord 1 = (2, 1) :=
  Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2BellCrossStepEdge

/-- **The three-stage composition on the entangled input**: the slot-by-slot
interleaved sequential program, the pre-entangled program with all CZ gates moved
earlier, and the branch of the `LocalClusterNetwork` sequential instrument on the
induced labels all give the same density operator (differing on the cluster-network
side by the **exact** factor `(2:ℂ)^2`). -/
example (h : GraphHistory graphBellWord) :
    graphActualBranch false graphBellWord h graphBellInput
      = (2:ℂ)^2 • (networkHistoryInstrument (List.ofFn graphBellWord) graphBellWord_legal).branch
          (Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2ClusterLabelCast graphBellWord h) graphBellInput := by
  rw [Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2Retiming_branch_eq graphBellWord graphBellWord_legal h graphBellInput]
  rw [Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2ClusterBranch_eq graphBellWord graphBellWord_legal h graphBellInput]
  have hcz : (networkCounts (List.ofFn graphBellWord)).2 = 1 := by
    rw [clause2BellCounts]
  rw [hcz, Nat.mul_one]

/-- The entangled Bell input is indeed a density operator, and the sum of the branches over all histories is exactly the Bell output. -/
example : IsDensityOperator graphBellInput ∧
    (∑ h : GraphHistory graphBellWord, graphActualBranch true graphBellWord h graphBellInput)
      = graphBellOutput :=
  ⟨(preentangled_graph_five_vertex_bell_consumer).1,
    (preentangled_graph_five_vertex_bell_consumer).2.2.2.1⟩

#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2_complete
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2Retiming_branch_eq
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2ClusterBranch_eq
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2ClusterForget_eq
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause2BellCrossStepEdge

/-! ## Concrete decision results (runnable, not `noncomputable`) -/

/-- The decision procedure hits on graph A (computably evaluated). -/
example : (mbqcFlowSearch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphHasFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputA Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputA).isSome = true :=
  Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1SearchFlowA

/-- The decision procedure hits in the gflow direction and misses in the flow direction on graph B. -/
example : (mbqcGFlowSearch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB
    (fun _ => MbqcPlane.XY)).isSome = true := Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1SearchGFlowB

example : (mbqcFlowSearch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphGFlowOnly Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputB Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputB).isSome = false :=
  Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1SearchFlowB_none

/-- The decision procedure misses in the flow direction on graph C. -/
example : (mbqcFlowSearch Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1GraphNoGFlow Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1InputC Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1OutputC).isSome = false :=
  Qatlib.Concepts.FiniteLocc.LOCCProgram.clause1SearchFlowC_none

/-- The odd-neighbourhood bitset (computed at the bit level) agrees with `mbqcOdd` bit by bit. -/
example {G : MbqcGraph 2} {S : Finset (Fin 2)} {v : Fin 2} :
    mbqcBitAt (mbqcOddBitset G S) v = true ↔ v ∈ mbqcOdd G S :=
  mbqcOddBitset_iff G S v

/-! ## The consumer of the RB original S convention -/

/-- The `RaussendorfBriegelCommunicationBounds` contract (part): the communication bit counts of the RB wire and
CNOT segments, the length and legality of the finite gate decomposition, and the
communication bit count of the Fig.2b two-output consumer — these are concrete
values under the **source S convention**, without applying the CZ-convention qubit
macro; and an **exact reduction** of the Fig.2b two-output **total trace**
hypothesis (the `hTP` of `rbFig2bTransfer`) is given: it is equivalent to the Gram
sum of all Kraus operators being the identity.

The Fig.2b part of this contract is **only a reduction**, not a proof of the total
trace itself: the term-by-term proof of the Gram identity `∑ s, ∑ z, K† K = 1`
(which needs the term-by-term expansion of the 8×8 source pulses in
`rbFig2bPulse`) is **not yet complete** and remains an outstanding obligation. -/
def RaussendorfBriegelCommunicationBounds : Prop :=
  rbWireCommBits = 1 ∧
  rbCnotCommBits = 2 ∧
  rbFig2bCommBits = 1 ∧
  rbFiniteGateDecomp.length = 7 ∧
  Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal 2 rbFiniteGateDecomp = true ∧
  (∀ (A : Operator 2),
    Matrix.trace (∑ s : Bool, rbFig2bBranch s A)
      = Matrix.trace ((∑ s : Bool, ∑ z : Bool,
          (rbFig2bKraus s z).conjTranspose * (rbFig2bKraus s z)) * A)) ∧
  (∀ (A : Operator 2),
    (∑ s : Bool, ∑ z : Bool,
        (rbFig2bKraus s z).conjTranspose * (rbFig2bKraus s z) = (1 : Operator 2)) →
      Matrix.trace (∑ s : Bool, rbFig2bBranch s A) = Matrix.trace A)

/-- The `RaussendorfBriegelCommunicationBounds` contract (part) is given by the published RB constants and the total-trace reduction proved on this development side. -/
example : RaussendorfBriegelCommunicationBounds := by
  refine ⟨rfl, rfl, rfl, rbFiniteGateDecomp_length, rbFiniteGateDecomp_legal, ?_, ?_⟩
  · intro A
    exact Qatlib.Concepts.FiniteLocc.LOCCProgram.clause3Fig2bGram_trace
  · intro A hK
    exact Qatlib.Concepts.FiniteLocc.LOCCProgram.clause3Fig2bTotalTrace_of_gram hK

/-- The exact reduction of the Fig.2b two-output total-trace hypothesis (stated separately for convenient term-by-term verification). -/
example {A : Operator 2} :
    Matrix.trace (∑ s : Bool, rbFig2bBranch s A)
      = Matrix.trace ((∑ s : Bool, ∑ z : Bool,
          (rbFig2bKraus s z).conjTranspose * (rbFig2bKraus s z)) * A) :=
  Qatlib.Concepts.FiniteLocc.LOCCProgram.clause3Fig2bGram_trace

#print axioms Qatlib.Concepts.MbqcFlow.FlowDecision.rbFiniteGateDecomp_legal
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause3Fig2bGram_trace
#print axioms Qatlib.Concepts.FiniteLocc.LOCCProgram.clause3Fig2bTotalTrace_of_gram

end Tests.MbqcCausalGraphNextRegression
