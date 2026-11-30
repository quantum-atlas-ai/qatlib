/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkLOCC
public import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetwork
public import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkDefs
public import Qatlib.Concepts.QuditTeleport.TeleportCore.CountedQuditTeleportation

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

namespace QatlibTests.MeasurementNetworkLOCCCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.QuditTeleport.TeleportCore

/-!
# MeasurementNetworkLOCCRegression — strict consumer of the measurement-network
construction package

This module is the strict consumer of
`QAtlaslib.Foundations.Channels.MeasurementNetworkLOCC`.  It checks
the package on concrete instances, on the boundary instances (the empty message
tree, the one-dimensional qudit, a run whose supply does not cover its
consumption), on the resource claims, on the reindexing bridge between a real
instrument and the leaves of a message tree, and on the general
conditional-unitary construction with its reference and zero-mass transports.
-/

namespace MeasurementNetworkLOCCRegression

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkLOCCDefs
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkLOCC
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkDefs
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetwork
open scoped Classical BigOperators ComplexOrder

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ### A concrete party-local teleportation network -/

/-- The two-qubit teleportation network: the teleportation macro prepares the
shared pair, reports the correction and applies it. -/
noncomputable def teleportNet : FiniteNetwork 2 2 :=
  .teleport (inferInstance : NeZero 2) 1 (by decide) (fun _ => .done 2)

/-- The party plan of that network: party `0` owns the teleportation node, party
`1` holds the other half of the shared pair, and the pair is *preshared*. -/
noncomputable def teleportPlan : PartyPlan teleportNet :=
  .teleport 0 1 true (fun _ => .done)

/-! ### The locality layer on the concrete network -/

/-- A party never records a step that another party owns. -/
example (o : Fin 2 × Fin 2)
    (a : PartyAction) (ha : a ∈ (teleportPlan : PartyPlan teleportNet).localRecord 0 ⟨o, ()⟩) :
    a.owner = 0 := by
  exact localRecord_owner (teleportPlan : PartyPlan teleportNet) 0 ⟨o, ()⟩ a ha

/-- The global trace is the interleaving of the parties' local records. -/
example (o : Fin 2 × Fin 2)
    (a : PartyAction) (ha : a ∈ (teleportPlan : PartyPlan teleportNet).actions ⟨o, ()⟩) :
    a ∈ (teleportPlan : PartyPlan teleportNet).localRecord a.owner ⟨o, ()⟩ := by
  exact actions_localRecord (teleportPlan : PartyPlan teleportNet) ⟨o, ()⟩ a ha

/-- The concrete network has exactly one teleportation step, owned by party `0`
and paired with party `1`. -/
example (o : Fin 2 × Fin 2) :
    (teleportPlan : PartyPlan teleportNet).teleportCount ⟨o, ()⟩ = 1 ∧
      (teleportPlan : PartyPlan teleportNet).presharedCount ⟨o, ()⟩ = 1 ∧
      (teleportPlan : PartyPlan teleportNet).freshCount ⟨o, ()⟩ = 0 := by
  exact ⟨rfl, rfl, rfl⟩

/-! ### The shared-entanglement inventory -/

/-- The preshared pair of the concrete run is consumed exclusively. -/
example (o : Fin 2 × Fin 2) :
    (teleportPlan : PartyPlan teleportNet).consumedSlots ⟨o, ()⟩ 0 1 = [0] ∧
      ((teleportPlan : PartyPlan teleportNet).consumedSlots ⟨o, ()⟩ 0 1).Nodup := by
  exact ⟨rfl, List.nodup_range⟩

/-- A supply that does not cover the consumption is infeasible: the run would
need a fresh pair instead of the missing preshared one. -/
example (o : Fin 2 × Fin 2) :
    (teleportPlan : PartyPlan teleportNet).supplyDeficit ⟨o, ()⟩
        { available := fun _ _ => 0, symmetric := by intro _ _; rfl } 0 1 = 1 := by
  rfl

/-- A supply that covers the consumption is feasible. -/
example (o : Fin 2 × Fin 2) (sup : EPRSupply)
    (h : (teleportPlan : PartyPlan teleportNet).presharedUsed ⟨o, ()⟩ 0 1 ≤ sup.available 0 1) :
    ((teleportPlan : PartyPlan teleportNet).consumedSlots ⟨o, ()⟩ 0 1).length ≤ sup.available 0 1 := by
  exact presharedUsed_le_available (teleportPlan : PartyPlan teleportNet) ⟨o, ()⟩ sup 0 1 h

/-! ### The split cost ledger -/

/-- The real resources of the concrete run: one fresh pair of dimension two, six
macro gates, one macro measurement, two transmitted bits, and no abstract
instrument call. -/
theorem teleportNet_resources (o : Fin 2 × Fin 2) :
    (teleportNet.resources ⟨o, ()⟩).freshPairDimensions = [2] ∧
      (teleportNet.resources ⟨o, ()⟩).bellPairsPrepared = 1 ∧
      (teleportNet.resources ⟨o, ()⟩).matrixGates = 6 ∧
      (teleportNet.resources ⟨o, ()⟩).macroMeasurements = 1 ∧
      (teleportNet.resources ⟨o, ()⟩).classicalBits = 2 ∧
      (teleportNet.resources ⟨o, ()⟩).abstractInstrumentCalls = 0 := by
  have hr := teleport_node_resources 1 (by decide) (fun _ => .done 2) o ()
  change teleportNet.resources ⟨o, ()⟩ = _ at hr
  rw [hr]
  simp [FiniteNetwork.resources, FiniteNetwork.events, eventResources]

/-- The concrete run: this network has no abstract instrument call; the macro
costs six gates and one macro measurement; the shared pair is consumed, not
prepared. -/
example (o : Fin 2 × Fin 2) :
    ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 0).abstractInstrumentCalls = 0 ∧
      ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 0).macroGates = 6 ∧
      ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 0).macroMeasurements = 1 ∧
      ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 0).presharedPairsUsed = 1 ∧
      ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 0).freshPairsPrepared = 0 := by
  simp only [PartyPlan.cost]
  have h := teleportNet_resources o
  rw [h.2.2.2.2.2, h.2.2.1, h.2.2.2.1]
  simp [PartyPlan.presharedCount, PartyPlan.freshCount, PartyPlan.actions, teleportPlan,
    countPresharedSteps, countFreshSteps]

/-- The macro's gate count is exactly six per macro measurement: an abstract
instrument call is charged no elementary gate. -/
example (o : Fin 2 × Fin 2) :
    ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 0).macroGates
      = 6 * ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 0).macroMeasurements := by
  exact cost_macro_gates (teleportPlan : PartyPlan teleportNet) ⟨o, ()⟩ 0

/-- The declared native cost is kept on its own line and never folded into the
macro's gate count. -/
example (o : Fin 2 × Fin 2) :
    ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 7).macroGates
      = ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 0).macroGates ∧
      ((teleportPlan : PartyPlan teleportNet).cost ⟨o, ()⟩ 7).declaredNativeGates = 7 := by
  exact ⟨rfl, rfl⟩

/-! ### The unknown-input loading -/

/-- The declared loading cost is the counted cost of the real program leaf. -/
example (o : Fin 2 × Fin 2) :
    (entangledInputLoading 2).gates = (quditProgramLeaf 2 o).gates ∧
      (entangledInputLoading 2).measurements = (quditProgramLeaf 2 o).measurements := by
  exact loading_cost_is_separate 2 o

/-- The teleportation macro acts on an arbitrary loaded input: the branch of the
real macro on the loaded operator is the actual branch, with no assumption at
all on the loaded operator. -/
example (U : Qatlib.Foundations.PureStateMath.Operator 2) (o : Fin 2 × Fin 2) (ρ : Qatlib.Foundations.PureStateMath.Operator 2) :
    networkBranch (teleportNet : FiniteNetwork 2 2) ⟨o, ()⟩ (U * ρ * Uᴴ)
      = networkBranch (FiniteNetwork.done 2) ()
          (quditActualBranchCore 2 o (U * ρ * Uᴴ)) := by
  exact loadedInput_teleport_branch U 1 (by decide) (fun _ => FiniteNetwork.done 2) o () ρ

/-! ### The message tree and the real network's message -/

/-- The boundary instance: the empty message tree has one leaf and depth zero. -/
example : (completeTree 0).depth = 0 ∧ Fintype.card (completeTree 0).Path = 1 := by
  decide

/-- A tree of depth three has eight leaves and every word has length three. -/
example (t : (completeTree 3).Path) :
    (completeTree 3).depth = 3 ∧ Fintype.card (completeTree 3).Path = 8 ∧
      ((completeTree 3).encode t).length = 3 := by
  refine ⟨completeTree_depth 3, completeTree_card 3, ?_⟩
  exact completeTree_encode_length 3 t

/-- The teleportation-type letter count: a qudit macro of dimension
`2 ^ width` reports `(2 ^ width) ^ 2` outcomes, and the complete message tree of
depth `2 * width` has exactly that many leaves. -/
example (width : ℕ) :
    Fintype.card (completeTree (2 * width)).Path = (2 ^ width) ^ 2 := by
  exact teleportType_letterCount width

/-- The message budget of the real network: the transmitted word is no longer
than the depth of the message tree. -/
example (T : BinaryMessageTree) (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin (Fintype.card T.Path)) 1 1)
    (next : FiniteNetwork 1 1) (o : Fin (Fintype.card T.Path)) :
    (T.encode ((Fintype.equivFin T.Path).symm o)).length ≤ T.depth := by
  exact messageNetwork_word_le_depth T I next o

/-! ### The redundancy amplification -/

/-- A redundant encoding multiplies the transmitted length. -/
example (r : ℕ) (w : List Bool) : (redundantEncode r w).length = r * w.length := by
  exact redundantEncode_length r w

/-! ### The multi-round collapse, scoped -/

/-- The concatenated word of a multi-round protocol is a function of the input
alone. -/
example (P : MultiRoundGuess (Fin 2) 2) (x y : Fin 2)
    (h : ∀ i, P.alice x i = P.alice y i) :
    (List.finRange 2).flatMap (P.alice x) = (List.finRange 2).flatMap (P.alice y) := by
  exact MultiRoundGuess.concatenated_eq_of_same_words P x y h

/-! ### The reindexing bridge: a real instrument on the leaves of a tree -/

/-- The shared Bell resource of the concrete protocol: the maximally entangled
two-qubit state, with a unit trace. -/
noncomputable def sharedBell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • Qatlib.Foundations.PureStateMath.Reflection.outerProduct (fun ij => if ij.1 = ij.2 then 1 else 0)

/-- The shared resource is positive semidefinite. -/
theorem sharedBell_positive : sharedBell.PosSemidef :=
  (Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_posSemidef _).smul (RCLike.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- The shared resource has unit trace. -/
theorem sharedBell_trace : Matrix.trace sharedBell = 1 := by
  norm_num [sharedBell, Matrix.trace, Qatlib.Foundations.PureStateMath.Reflection.outerProduct_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.smul_apply]

/-- The four leaves of the complete tree of depth two, relabelled onto `Fin 4`. -/
noncomputable def fourPathEquiv : Fin 4 ≃ (completeTree 2).Path :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, completeTree_card]; norm_num)

/-- The real four-outcome instrument, relabelled onto `Fin 4`: the qudit
correction macro of the two-qubit system, whose four outcomes are relabelled
without any change of quantum content. -/
noncomputable def quditFour : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 4) 2 2 :=
  instrumentReindex (quditCorrectedInstrument 2) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)

/-- **The reindexing changes no branch.**  The relabelled instrument at the
outcome `o` is the original branch at the corresponding outcome. -/
example (o : Fin 4) (ρ : Qatlib.Foundations.PureStateMath.Operator 2) :
    quditFour.branch o ρ = (1 / 4 : ℂ) • ρ := by
  rw [quditFour, instrumentReindex_branch, quditCorrectedInstrument_branch]
  norm_num

/-- **The reindexed instrument still preserves the trace.** -/
example (A : Qatlib.Foundations.PureStateMath.Operator 2) :
    Matrix.trace (∑ o, quditFour.branch o A) = Matrix.trace A :=
  instrumentReindex_total (quditCorrectedInstrument 2) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) A

/-- **The reindexed instrument forgets to the same map.** -/
example (ρ : Qatlib.Foundations.PureStateMath.Operator 2) : quditFour.forget.map ρ
    = (quditCorrectedInstrument 2).forget.map ρ :=
  instrumentReindex_forget (quditCorrectedInstrument 2) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) ρ

/-- **The real protocol.**  Alice's instrument is the real four-outcome macro,
relabelled onto the leaves of the complete tree of depth two; Bob's decoder is
the computational-basis measurement of his qubit. -/
noncomputable def realProtocol : FinGuessProtocol (Fin 2) (completeTree 2) 2 2 2 2 4 where
  alice _ := quditFour
  bob _ := Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument
  reindex := fourPathEquiv

/-- **The bridge is exact.**  The success probability of the tree-indexed
protocol is the success probability of the real protocol, computed on the real
outcomes. -/
example :
    realProtocol.toTree.success sharedBell (fun _ => 1 / 2)
      = ∑ x, ∑ o, (1 / 2 : ℝ) * Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (realProtocol.bob o)
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst (tensorLeft ((realProtocol.alice x).branch o) sharedBell)) x := by
  exact FinGuessProtocol.success_eq realProtocol sharedBell (fun _ => 1 / 2)

/-- **The guessing bound reaches the real protocol.**  The tree of depth two has
four leaves, so the success is at most `2 ^ 2 / 2`. -/
example :
    realProtocol.toTree.success sharedBell (fun _ => 1 / 2) ≤ (2 : ℝ) ^ 2 / 2 := by
  have hC : (completeTree 2).depth ≤ 2 := Nat.le_of_eq (completeTree_depth 2)
  exact clause7_real_protocol_bound realProtocol sharedBell sharedBell_positive sharedBell_trace 2 hC

/-- The same protocol, stated with the leaves of the tree as the message set. -/
noncomputable def treeProtocol : MessageGuessProtocol (Fin 2) (completeTree 2).Path 2 2 2 2 where
  alice x := (realProtocol.toTree).alice x
  bob := (realProtocol.toTree).bob

/-- The general one-way bound, in the tree instance of this package: the success
is at most the number of messages times the uniform prior, and the tree of depth
two has four leaves. -/
example : treeProtocol.success sharedBell (fun _ => 1 / 2) ≤ (2 : ℝ) := by
  have h := clause7_general_message_bound treeProtocol sharedBell sharedBell_positive sharedBell_trace
  rw [completeTree_card] at h
  norm_num at h
  exact h

/-! ### The counterexample boundary of the letter counting -/

/-- Six messages of at most two bits each: more than `2 ^ 2` of them. -/
example : (∀ (i : Fin 6), (counterWords i).length ≤ 2) ∧ 2 ^ 2 < Fintype.card (Fin 6) :=
  ⟨counterWords_length_le, counterWords_card_gt⟩

/-- The same six words are *not* prefix-free, which is exactly the hypothesis
the fixed count `2 ^ C` needs. -/
example : ¬ PrefixFree counterWords := counterWords_not_prefixFree

/-! ### The general conditional-unitary instrument -/

/-- The identity is a unitary correction of any dimension. -/
theorem one_unitary (E : ℕ) : (1 : Qatlib.Foundations.PureStateMath.Operator E) ∈ Matrix.unitaryGroup (Fin E) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp

/-- A two-outcome instrument with one impossible outcome: the branch of the
impossible outcome has zero mass. -/
noncomputable def halfInstrument : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (fun o => if o = 0 then 1 else 0) (by simp)

/-- **The corrected branch.**  The conditional unitary is applied to the
original branch, for an arbitrary instrument and an arbitrary unitary. -/
example (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) (o : Fin 2) (ρ : Qatlib.Foundations.PureStateMath.Operator 2) :
    (conditionalUnitaryInstrument I (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2)) (fun _ => one_unitary 2)).branch o ρ
      = (1 : Qatlib.Foundations.PureStateMath.Operator 2) * (I.branch o ρ) * (1 : Qatlib.Foundations.PureStateMath.Operator 2)ᴴ := by
  exact conditionalUnitaryInstrument_branch I (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2)) (fun _ => one_unitary 2) o ρ

/-- **The corrected instrument is a legitimate instrument**, and its forgetting
semantics is the sum of the corrected branches. -/
example (ρ : Qatlib.Foundations.PureStateMath.Operator 2) :
    (conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
      (fun _ => one_unitary 2)).forget.map ρ
      = ∑ o, (1 : Qatlib.Foundations.PureStateMath.Operator 2) * (halfInstrument.branch o ρ) * (1 : Qatlib.Foundations.PureStateMath.Operator 2)ᴴ := by
  exact conditionalUnitaryInstrument_forget halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
    (fun _ => one_unitary 2) ρ

/-- **The reference transport of the corrected instrument**, at an empty
reference register and at a one-qubit reference. -/
example (ρ : Matrix (Fin 2 × Fin 0) (Fin 2 × Fin 0) ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst
        (∑ o, tensorLeft
          ((conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
            (fun _ => one_unitary 2)).branch o) ρ)
      = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst ρ := by
  exact conditionalUnitaryInstrument_reference halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
    (fun _ => one_unitary 2) 0 ρ

example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst
        (∑ o, tensorLeft
          ((conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
            (fun _ => one_unitary 2)).branch o) ρ)
      = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst ρ := by
  exact conditionalUnitaryInstrument_reference halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
    (fun _ => one_unitary 2) 2 ρ

/-- **A correction cannot create probability from a zero-mass branch.** -/
example (ρ : Qatlib.Foundations.PureStateMath.Operator 2) (o : Fin 2) (hρ : ρ.PosSemidef)
    (hz : Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
        (fun _ => one_unitary 2)) ρ o = 0) :
    (conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
      (fun _ => one_unitary 2)).branch o ρ = 0 := by
  exact conditionalUnitaryInstrument_zero halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
    (fun _ => one_unitary 2) ρ o hρ hz

/-- **The general transports hold for the corrected family.**  The reference
marginal is unchanged, and the branch is trace-nonincreasing on the positive
shared resource. -/
example :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst
        (∑ o, tensorLeft
          ((conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
            (fun _ => one_unitary 2)).branch o) sharedBell)
      = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst sharedBell := by
  exact (clause6_general_transport
      (fun o => (conjBranch ((1 : Qatlib.Foundations.PureStateMath.Operator 2))).comp (halfInstrument.branch o))
      (fun A => (conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
        (fun _ => one_unitary 2)).total A)).1
      2 sharedBell

example :
    (Matrix.trace (tensorLeft
          ((conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
            (fun _ => one_unitary 2)).branch 0) sharedBell)).re
      ≤ (Matrix.trace sharedBell).re := by
  exact (clause6_general_transport
      (fun o => (conjBranch ((1 : Qatlib.Foundations.PureStateMath.Operator 2))).comp (halfInstrument.branch o))
      (fun A => (conditionalUnitaryInstrument halfInstrument (fun _ => (1 : Qatlib.Foundations.PureStateMath.Operator 2))
        (fun _ => one_unitary 2)).total A)).2
      (fun o => (completelyPositive_conjBranch ((1 : Qatlib.Foundations.PureStateMath.Operator 2))).comp (halfInstrument.cp o)) 2
      sharedBell sharedBell_positive 0

/-! ### The qudit correction at an arbitrary finite reference -/

/-- The corrected macro branch is the uniform scalar on the joint operator, for
every finite reference dimension — including the empty one. -/
example (ρ : Matrix (Fin 2 × Fin 0) (Fin 2 × Fin 0) ℂ) (o : Fin 2 × Fin 2) :
    tensorLeft ((quditCorrectedInstrument 2).branch o) ρ = (1 / (2 : ℂ) ^ 2) • ρ := by
  exact (clause6_qudit_reference (n := 2) (R := 0) (ρ := ρ)).1 o

example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    (∑ o : Fin 2 × Fin 2, tensorLeft ((quditCorrectedInstrument 2).branch o) ρ) = ρ := by
  exact (clause6_qudit_reference (n := 2) (R := 3) (ρ := ρ)).2

/-! ### The explicit accounting of the shared entanglement -/

/-- The concrete run: one preshared pair consumed, no fresh pair, one
teleportation step; the ledger records exactly that. -/
example (o : Fin 2 × Fin 2) :
    (teleportPlan : PartyPlan teleportNet).entanglementLedger ⟨o, ()⟩
      = { sharedEprUsed := 1, eprCreated := 0, teleportSteps := 1 } := by
  rfl

/-- The accounting law of the concrete run. -/
example (o : Fin 2 × Fin 2) :
    (teleportPlan : PartyPlan teleportNet).presharedCount ⟨o, ()⟩
      + (teleportPlan : PartyPlan teleportNet).freshCount ⟨o, ()⟩
      = (teleportPlan : PartyPlan teleportNet).teleportCount ⟨o, ()⟩ := by
  exact (clause6_entanglement_accounting teleportNet (teleportPlan : PartyPlan teleportNet) ⟨o, ()⟩).1

/-- The fresh pairs of the real record are the qudit dimensions of the
teleportation events: the concrete run prepares one pair of dimension two. -/
example (o : Fin 2 × Fin 2) :
    (teleportNet.resources ⟨o, ()⟩).freshPairDimensions = [2] :=
  (teleportNet_resources o).1

/-! ### The contract theorems themselves -/

/-- The `clause6_complete` package is established. -/
example : True := by
  have _ := clause6_complete
  trivial

/-- The `clause7_complete` package is established. -/
example : True := by
  have _ := clause7_complete
  trivial

end MeasurementNetworkLOCCRegression
end QatlibTests.MeasurementNetworkLOCCCoreRegression
