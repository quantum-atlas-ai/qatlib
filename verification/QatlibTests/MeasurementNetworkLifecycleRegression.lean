/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementNetwork

@[expose] public section

open Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetwork
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementNetwork

/-! Consumers for the actual Bell lifecycle, the full reference system, and the same-run resources. -/
namespace QatlibTests.MeasurementNetworkLifecycle
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
noncomputable section

/-- Takes a genuinely entangled input, rather than only checking a single pure state without a reference. -/
def entangledInput : Joint 2 := outerProduct (quditResource 2)

example (o : Outcome) : run entangledInput o=
    some (.finished (((1:ℂ)/4) • entangledInput),completedReceipt) := run_reference _ o

example : (∑o : Outcome,discard (branchBeforeDiscard entangledInput o))=entangledInput :=
  forget_reference _

/-- A genuinely mixed input; the branches are not renormalized and only add up after forgetting. -/
example (o : Outcome) : run (((1:ℂ)/2) • (1:Matrix (Fin 2×Fin 1) (Fin 2×Fin 1) ℂ)) o=
    some (.finished (((1:ℂ)/4) • (((1:ℂ)/2) • 1)),completedReceipt) := run_reference _ o

example (R : ℕ) (X : Joint R) (o : Outcome) :
    relabelGate (quditReferenceEquiv 2 R) (branchBeforeDiscard X o)=
      ((1:ℂ)/4) • TensorGate (outerProduct (Qatlib.Foundations.PureStateMath.Ket o)) X :=
  consumed_pair_factorization X o

example (R : ℕ) (X : Joint R) :
    relabelGate (preparedReferenceEquiv R) (applyGates prepareGates (allocate X))=
      TensorGate X (outerProduct (quditResource 2)) := preparation_resource X

/-- Across the four possible outcomes, the run still consumes only one EPR pair, one joint measurement, and two message bits. -/
example : Fintype.card Outcome=4 ∧ completedReceipt.prepared=1 ∧
    completedReceipt.consumed=1 ∧ completedReceipt.measurements=1 ∧
    completedReceipt.bits=2 ∧ completedReceipt.gates=6 := by
  norm_num [Outcome,completedReceipt]

example (R : ℕ) (X : Joint R) (o : Outcome) :
    ∃ts,history (actions o) (initial X)=some ts ∧
      (ts.map (fun s => auxiliaryCount s.1)).foldl max 0=2 := peak_from_history X o

example (R : ℕ) (X : Joint R) (o : Outcome) :
    ∃ts, history (actions o) (initial X)=some ts ∧
      ts.map (fun s => availablePair s.1)=[0,0,1,1,1,0,0,0,0] ∧
      (∀s∈ts,s.2.consumed ≤ s.2.prepared) := history_inventory X o

example : quditMessage 2 1 (0,1)=[false,true] ∧
    quditDecodeMessage 2 1 [false,true]=some (0,1) := by decide

/-- Bob really reads the received buffer; malformed messages do not bypass the decoder. -/
example (R : ℕ) (A : Full R) (r : Receipt) : step .correct (.sent A [],r)=none := by
  simp [step,quditDecodeMessage]

example (R : ℕ) (A : Full R) (r : Receipt) :
    step .correct (.sent A [false,true],r)=
      some (.corrected (applyGates (correctionGates (0,1)) A),{r with gates:=r.gates+2}) := by
  have hd : quditDecodeMessage 2 1 [false,true]=some (0,1) := by decide
  simp only [step,hd,correctionGates,List.length_cons,List.length_nil]

example (R : ℕ) (A : Full R) (r : Receipt) :
    step (.measure (0,0)) (.measured A (0,1),r)=none := (no_pair_reuse A r (0,1) (0,0)).1

example (R : ℕ) (X : Joint R) :
    step .prepare (initial X)=none ∧ step .correct (initial X)=none := ⟨rfl,rfl⟩

example (R : ℕ) (X : Joint R) (r : Receipt) :
    step .correct (.finished X,r)=none := (no_use_after_discard X r (0,0)).2.1

example (R : ℕ) (X : Joint R) (o : Outcome) :
    discard (branchBeforeDiscard X o)=
      tensorLeft (Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetwork.networkBranch network (transcript o)) X :=
  reference_network_bridge X o

example (o : Outcome) : (network.resources (transcript o)).bellPairsPrepared=1 ∧
    (network.resources (transcript o)).matrixGates=6 ∧
    (network.resources (transcript o)).classicalBits=2 := by
  rw [network_resources]
  exact ⟨rfl,rfl,rfl⟩

end
end QatlibTests.MeasurementNetworkLifecycle
