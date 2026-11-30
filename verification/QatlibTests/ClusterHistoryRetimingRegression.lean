/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.MbqcFlow.PreEntanglement.HistoryLedger
import Qatlib.Concepts.MbqcFlow.PreEntanglement.NetworkInstrument

/-!
# Cluster history retiming regression

The five-site Bell pattern has distinct nonzero histories, a genuinely
outcome-dependent terminal correction, and a slot after which only one binary
outcome has been sent. The tests use the published physical compiler and densities.
-/

set_option warningAsError true

open Qatlib Matrix
open Qatlib.Concepts.ClusterPatterns.Preentangled
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.PreEntanglement
open scoped BigOperators

/-- A Bell history with a nonzero first outcome and a zero second outcome. -/
private def firstOutcome : GraphHistory graphBellWord :=
  ⟨![true, false, false], by decide⟩

/-- The Bell history with two zero outcomes. -/
private def zeroOutcomes : GraphHistory graphBellWord := ⟨fun _ => false, by simp⟩

example : firstOutcome ≠ zeroOutcomes := by
  intro h
  have hb := congrArg (fun x : GraphHistory graphBellWord => x.1 0) h
  change true = false at hb
  cases hb

example : Function.Bijective (networkLeafIndex graphBellWord) :=
  (network_leaf_index_bijective graphBellWord).1

example : (networkLeafIndex graphBellWord firstOutcome).val = 2 := rfl

example : (networkInstrument graphBellWord graphBellWord_legal).branch firstOutcome graphBellInput =
    (1/4 : ℂ) • graphBellOutput := by
  rw [network_instrument_branch graphBellWord graphBellWord_legal true]
  exact preentangled_graph_five_vertex_bell_consumer.2.2.2.2 firstOutcome |>.1

example :
    phasedReferenceBranch false graphBellWord firstOutcome 2 Complex.I
        (TensorGate graphBellInput (1 : Operator 2)) =
      graphActualReference true graphBellWord firstOutcome 2
        (TensorGate graphBellInput (1 : Operator 2)) := by
  exact phased_sequential_reference_eq graphBellWord graphBellWord_legal firstOutcome
    2 Complex.I Complex.norm_I _

example : Matrix.traceNorm
    (networkEventDensity false graphBellWord {firstOutcome} graphBellInput) = 1/4 := by
  classical
  rw [network_event_trace_norm graphBellWord graphBellWord_legal false _ _
    graphBell_states_density.1]
  norm_num [graphWireCount, graphBellWord, List.ofFn_succ, networkCounts]

/-- The output test for the computational basis state with unequal bits. -/
private def unequalBitFilter : Operator 4 := Matrix.diagonal (fun i => if i = 1 then 1 else 0)

example : unequalBitFilter 1 1 = 1 := by
  simp [unequalBitFilter]

example : unequalBitFilter * graphActualBranch false graphBellWord firstOutcome graphBellInput *
    unequalBitFilterᴴ = 0 := by
  have hrow (j : Fin 4) : graphBellOutput 1 j = 0 := by
    have hstate : graphBellOutputState 1 = 0 := by
      change teleportBellResource (false, true) = 0
      simp [teleportBellResource_apply']
    change outerProduct graphBellOutputState 1 j = 0
    simp [outerProduct_apply, hstate]
  have hk : unequalBitFilter * graphBellOutput = 0 := by
    ext i j
    rw [unequalBitFilter, Matrix.diagonal_mul]
    by_cases hi : i = 1
    · subst i
      simp [hrow]
    · simp [hi]
  have hb := (preentangled_graph_five_vertex_bell_consumer.2.2.2.2 firstOutcome).1
  have hz : (trace (unequalBitFilter * graphActualBranch true graphBellWord firstOutcome
      graphBellInput * unequalBitFilterᴴ)).re = 0 := by
    rw [hb, Matrix.mul_smul, hk]
    simp
  exact network_zero_filtered_branch_transport graphBellWord graphBellWord_legal true firstOutcome
    graphBellInput graphBell_states_density.1.1 unequalBitFilter hz

example :
    ∀ (R : ℕ) (X : Matrix (Fin 4 × Fin R) (Fin 4 × Fin R) ℂ),
      (∑ h ∈ (∅ : Finset (GraphHistory graphBellWord)),
        graphActualReference true graphBellWord h R X) = 0 := by
  have hz : (trace (networkEventDensity false graphBellWord ∅ graphBellInput)).re = 0 := by
    simp [networkEventDensity]
  exact (network_zero_event_transport graphBellWord graphBellWord_legal false _ _
    graphBell_states_density.1 hz).2

example : (graphProgramLeaf true graphBellWord firstOutcome).outcomes = [(2, 1), (2, 0)] := by
  calc
    _ = [firstOutcome.1 0, firstOutcome.1 2].map binaryOutcome := by
      rw [network_leaf_outcomes, (graphBell_leaf_resources firstOutcome).1]
    _ = [(2, 1), (2, 0)] := rfl

example : (graphProgramLeaf true graphBellWord firstOutcome).gates = 12 ∧
    (graphProgramLeaf true graphBellWord zeroOutcomes).gates = 10 := by
  exact ⟨(graphBell_leaf_resources firstOutcome).2.trans (by decide),
    (graphBell_leaf_resources zeroOutcomes).2.trans (by decide)⟩

example : (historyLedger graphBellWord 1).sentBits = 1 ∧
    (graphProgramLeaf true graphBellWord firstOutcome).measurements =
      (historyLedger graphBellWord 1).measurements + 1 := by
  have h := network_leaf_prefix_ledger graphBellWord firstOutcome 1
  constructor
  · rfl
  · exact h.2.1

#print axioms phased_sequential_reference_eq
#print axioms network_instrument_branch
#print axioms network_reference_event
#print axioms network_event_trace_norm
#print axioms network_zero_branch_transport
#print axioms network_zero_filtered_branch_transport
#print axioms network_zero_event_transport
#print axioms network_leaf_outcomes
#print axioms network_leaf_index_bijective
#print axioms frame_eq_of_prefix_message_eq
#print axioms network_leaf_prefix_ledger
#print axioms network_feedback_bound
