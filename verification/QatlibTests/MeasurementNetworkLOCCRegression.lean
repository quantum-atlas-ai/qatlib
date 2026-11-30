/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetwork
public import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkDefs
public import Qatlib.Concepts.QuditTeleport.TeleportCore.CountedQuditTeleportation
public import QatlibTests.MeasurementNetworkLOCCCoreRegression
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.LocalResourceNetworkDefs
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.LocalResourceNetwork
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementNetworkDefs
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementNetworkRefined
public import QatlibTests.MeasurementNetworkLifecycleRegression

@[expose] public section

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QuditTeleport.TeleportCore
open QatlibTests.MeasurementNetworkLOCCCoreRegression.MeasurementNetworkLOCCRegression
open QatlibTests.MeasurementNetworkLOCCCoreRegression
open Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkDefs
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementNetworkLOCCDefs
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementNetwork
open Qatlib.Concepts.FiniteLocc.LOCCProgram.LocalResourceNetworkDefs
open Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementNetworkRefined

/-! The consumers below are the strict consumers of the construction layer for
the tensor-local resource network and the interactive message tree.  They check
the construction on concrete instances, on the boundary instances (a shared pair
claimed twice, the empty conversation, the empty message tree), on the supply
and its price, and on the causality of the two-way protocol. -/

namespace QatlibTests
namespace MeasurementNetworkLOCCRegression

open Matrix
open scoped Classical BigOperators ComplexOrder

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ### The tensor-local resource network -/

/-- The Bell state of two qubits, used as the entangled joint input of the
reference branch. -/
noncomputable def entangledJoint : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • outerProduct (fun ij => if ij.1 = ij.2 then 1 else 0)

/-- **The EPR factor is a normalised positive state.** -/
example : eprFactor.PosSemidef ∧ Matrix.trace eprFactor = 1 ∧
    eprFactor = (1 / 2 : ℂ) • outerProduct (fun ij => if ij.1 = ij.2 then 1 else 0) :=
  ⟨eprFactor_psd, eprFactor_trace, eprFactor_canonical⟩

/-- **The inventory of shared pairs is a normalised positive state.** -/
example (m : ℕ) : (eprInventory m).PosSemidef ∧ Matrix.trace (eprInventory m) = 1 :=
  ⟨eprInventory_psd m, eprInventory_trace m⟩

/-- **Two parties act alternately on two different shared pairs.**  The joint
state stays a product over the slots: each claimed pair carries only its own
action, and no pair is touched twice. -/
example (A₁ A₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    slotAction 2 1 A₂ * (slotAction 2 0 A₁ * eprInventory 2 * (slotAction 2 0 A₁)ᴴ)
        * (slotAction 2 1 A₂)ᴴ
      = productMatrix (fun j' =>
          if j' = 0 then A₁ * eprFactor * A₁ᴴ else if j' = 1 then A₂ * eprFactor * A₂ᴴ
          else eprFactor) := by
  exact two_slot_consumption 2 0 1 (by decide) A₁ A₂

/-- **A shared pair cannot be claimed twice.**  The exclusivity statement
carries the distinctness of the two claims; the two claims of the alternating
run are indeed distinct slots. -/
example : (0 : Fin 2) ≠ (1 : Fin 2) ∧
    ∀ (m : ℕ) (j₁ j₂ : Fin m), j₁ ≠ j₂ →
      ∀ A₁ A₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        slotAction m j₂ A₂ * (slotAction m j₁ A₁ * eprInventory m * (slotAction m j₁ A₁)ᴴ)
            * (slotAction m j₂ A₂)ᴴ
          = productMatrix (fun j' =>
              if j' = j₁ then A₁ * eprFactor * A₁ᴴ else if j' = j₂ then A₂ * eprFactor * A₂ᴴ
              else eprFactor) :=
  ⟨by decide, fun m j₁ j₂ h A₁ A₂ => two_slot_consumption m j₁ j₂ h A₁ A₂⟩

/-- **The locality law on the entangled reference branch.**  A local channel of
the first party leaves the marginal of the second party untouched, for the
entangled joint input and for a non-trivial reference dimension. -/
example :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst (localChannel (fun _ : Fin 1 => (1 : Operator 2)) entangledJoint)
      = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst entangledJoint := by
  refine localChannel_reference_preserved (fun _ : Fin 1 => (1 : Operator 2)) ?_ entangledJoint
  simp

/-- **The record-feedback instrument acts locally.**  A general
Kraus-complete instrument of the first party leaves the entangled reference
branch untouched. -/
example :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst (∑ _ : Fin 1, localConj ((1 : Operator 2)) entangledJoint)
      = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst entangledJoint := by
  refine localInstrument_reference_preserved (fun _ : Fin 1 => (1 : Operator 2)) ?_ entangledJoint
  simp

/-- **A local unitary correction is a local operation.** -/
example :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst
        (localChannel (fun _ : Fin 1 => (1 : Operator 2)) entangledJoint)
      = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst entangledJoint := by
  refine localUnitary_reference_preserved (1 : Operator 2) ?_ entangledJoint
  rw [Matrix.mem_unitaryGroup_iff']
  simp

/-- **The real two-qubit factory circuit produces the Bell factor.** -/
example : outerProduct (eprFactoryUnitary *ᵥ e00) = eprFactor := eprFactoryOutput_eq

/-- **The supply has a price and a release schedule.** -/
example (m : ℕ) : (eprFactoryGates m).length = 2 * m := eprFactoryGates_length m

example (inv : EPRInventory) : inv.gateCost = 2 * inv.slots := EPRInventory.gateCost_eq inv

/-- **The inventory with its release schedule is a normalised positive state.** -/
example (inv : EPRInventory) : inv.state.PosSemidef ∧ Matrix.trace inv.state = 1 :=
  ⟨inv.state_psd, inv.state_trace⟩

/-- **The tensor-local resource network contract is established.** -/
example : True := by
  have _ := LocalResourceNetwork.clause6_complete
  trivial

/-! ### The interactive message tree -/

/-- **A two-round interactive protocol in which Bob's reply changes Alice's next
message.**  In round one Alice sends her bit and Bob answers with a fixed
public reply; in round two Alice sends *Bob's* reply back, and Bob answers with
its complement. -/
def twoRoundProtocol : InteractiveGuess Bool 2 where
  alice x i past := match i with
    | ⟨0, _⟩ => [x]
    | ⟨1, _⟩ => past (Fin.castLE (Nat.le_refl 1) ⟨0, by decide⟩)
  bob i past := match i with
    | ⟨0, _⟩ => [true]
    | ⟨1, _⟩ => (past (Fin.castLE (Nat.le_refl 1) ⟨0, by decide⟩)).map not
  guess _ _ := false

/-- **The conversation really has two rounds, and Alice's second message is
Bob's first reply — not her own first message.** -/
example : (twoRoundProtocol.transcript false).1 ⟨1, by omega⟩ = [true] ∧
    (twoRoundProtocol.transcript false).1 ⟨0, by omega⟩ = [false] ∧
    (twoRoundProtocol.transcript false).1 ⟨1, by omega⟩
      ≠ (twoRoundProtocol.transcript false).1 ⟨0, by omega⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- **The realised conversation is causal in both directions.** -/
example (x : Bool) (j : Fin 2) :
    (twoRoundProtocol.transcript x).1 j
      = twoRoundProtocol.alice x j (before (twoRoundProtocol.transcript x).2 j) ∧
    (twoRoundProtocol.transcript x).2 j
      = twoRoundProtocol.bob j (before (twoRoundProtocol.transcript x).1 j) :=
  ⟨twoRoundProtocol.transcript_alice x j, twoRoundProtocol.transcript_bob x j⟩

/-- **The conversation is determined by the input.** -/
example (x y : Bool) (h : x = y) : twoRoundProtocol.transcript x = twoRoundProtocol.transcript y :=
  twoRoundProtocol.transcript_deterministic x y h

/-- **The boundary instance: a protocol with no rounds has an empty
conversation.** -/
example (P : InteractiveGuess Bool 0) (x : Bool) :
    P.transcript x = (fun _ => [], fun _ => []) := by
  rfl

/-- **The Kraft mass of the complete tree of depth two is at most four.** -/
example : treeKraftMass (completeTree 2) 2 ≤ 2 ^ 2 := by
  refine tree_kraft_le_one 2 (completeTree 2) ?_
  rw [completeTree_depth]

/-- **The leaves of a real message tree are a prefix-free code.** -/
example (T : BinaryMessageTree) (p q : T.Path) (h : p ≠ q) :
    ¬ List.IsPrefix (T.encode p) (T.encode q) :=
  tree_leaves_prefix_free T p q h

/-- **A non-uniform prefix code is exactly the boundary the counting hypothesis
excludes.**  The six fixed counter-words are of at most two bits each, there
are more than `2 ^ 2` of them, and they are *not* prefix-free. -/
example : (∀ (i : Fin 6), (counterWords i).length ≤ 2) ∧ 2 ^ 2 < Fintype.card (Fin 6) ∧
    ¬ PrefixFree counterWords :=
  ⟨counterWords_length_le, counterWords_card_gt, counterWords_not_prefixFree⟩

/-- **The redundancy cost of a conversation.**  A conversation of `C` bits sent
with redundancy `r` costs `r * C` bits, and the one-way guessing bound
`2 ^ C / N` degrades accordingly. -/
example (r C : ℕ) (w : List Bool) (h : w.length = C) :
    (redundantEncode r w).length = r * C := redundant_budget r C w h

example (r C : ℕ) : (2 : ℝ) ^ (C * r) = ((2 : ℝ) ^ C) ^ r := redundant_bound_degrades r C

/-- **The interactive message tree contract is established.** -/
example : True := by
  have _ := LocalResourceNetwork.clause7_complete
  trivial


/-! ### The general instrument / feed-forward and the letter count -/

/-- The computational-basis projector of the first qubit. -/
def proj00 : Operator 2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- The computational-basis projector of the second qubit. -/
def proj11 : Operator 2 := fun i j => if i = 1 ∧ j = 1 then 1 else 0

/-- **A concrete two-record family on a qubit.**  The records of the
computational-basis measurement, with the identity as the record-conditioned
correction. -/
def qubitRecordFamily : RecordConditionedFamily 2 2 where
  kraus := fun k => if k.val = 0 then proj00 else proj11
  correct := fun _ => 1

/-- **The concrete family is complete.**  The two records partition the total
mass of the party. -/
theorem qubitRecordFamily_complete : qubitRecordFamily.complete := by
  ext i j
  simp only [qubitRecordFamily, Matrix.add_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [proj00, proj11]

/-- **The corrections of the concrete family are unitaries.** -/
theorem qubitRecordFamily_correct_unitary : qubitRecordFamily.correct_unitary := by
  intro m
  rw [Matrix.mem_unitaryGroup_iff']
  simp [qubitRecordFamily]

/-- **The concrete family carries a legitimate instrument.** -/
example : (∀ k, Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive ((qubitRecordFamily.instrument
    qubitRecordFamily_complete).branch k)) ∧
    (∀ A : Operator 2,
        Matrix.trace (∑ k, (qubitRecordFamily.instrument
          qubitRecordFamily_complete).branch k A) = Matrix.trace A) :=
  clause6_record_instrument qubitRecordFamily qubitRecordFamily_complete

/-- **The corrected branch of the concrete family.**  The record's Kraus map
conjugated by the record's correction. -/
example (ρ : Operator 2) (k : Fin 2) :
    (qubitRecordFamily.corrected qubitRecordFamily_complete
        qubitRecordFamily_correct_unitary).branch k ρ
      = (1 : Operator 2) * ((if k.val = 0 then proj00 else proj11) * ρ
              * (if k.val = 0 then proj00 else proj11)ᴴ) * (1 : Operator 2)ᴴ := by
  exact (clause6_corrected_branch qubitRecordFamily qubitRecordFamily_complete
    qubitRecordFamily_correct_unitary ρ k).1

/-- **The forgetting semantics of the concrete family.**  The marginal of the
second party is unchanged by the corrected feed-forward of the first party,
on the entangled joint input. -/
example : Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst
      (qubitRecordFamily.forget qubitRecordFamily_complete
        qubitRecordFamily_correct_unitary entangledJoint)
    = Qatlib.Concepts.AdaptiveCP.BranchTrace.partialTraceFirst entangledJoint :=
  clause6_forgetting_transport qubitRecordFamily qubitRecordFamily_complete
    qubitRecordFamily_correct_unitary entangledJoint

/-- **The shared entanglement of the corrected network is accounted for
explicitly.**  Two records carried by two shared pairs cost six gates: four
factory gates and two correction gates. -/
example : (canonicalLedger 2 2 (by omega)).price = 2 * 2 + 2 ∧
    (canonicalLedger 2 2 (by omega)).factoryGates = (eprFactoryGates 2).length ∧
    (canonicalLedger 2 2 (by omega)).correctionGates = 2 :=
  clause6_shared_accounting (by omega)

/-- **The feasibility of the corrected network.**  A shared pair carries at most
one record. -/
example (L : CorrectedNetworkLedger 3 2) : 3 ≤ 2 :=
  clause6_ledger_feasible L

/-- **The price of the corrected qutrit teleportation programme.**  The qutrit
teleportation reports nine records; the corrected run is priced at twenty-seven
gates. -/
example : (canonicalLedger (3 ^ 2) (3 ^ 2) (by omega)).price = 3 * 3 ^ 2 :=
  clause6_qudit_ledger 3

/-- A concrete prefix-free code of budget two. -/
def twoWordCode : Fin 2 → List Bool
  | 0 => [false, false]
  | 1 => [true, true]

/-- **The general letter count.**  A prefix-free code of budget `C` carries at
most `2 ^ C` messages: here the two words `[false, false]` and `[true, true]`
fit the budget two, and there are at most four such words. -/
example : Fintype.card (Fin 2) ≤ 2 ^ 2 :=
  clause7_general_letter_count
    (K := { word := twoWordCode
            word_le := fun m => by fin_cases m <;> rfl
            prefix_free := by
              intro a b hab h
              fin_cases a <;> fin_cases b <;> simp_all [twoWordCode, List.IsPrefix] })

/-- **The `2 ^ (-C)` step for the real qudit teleportation programme.**  The
qubit teleportation of half-width one reports four records, and the real
programme's words are a prefix-free code of width two. -/
example : Fintype.card (Fin 2 × Fin 2) ≤ 2 ^ (2 * 1) ∧
    Fintype.card (Fin 2 × Fin 2) = 2 ^ 2 := by
  refine ⟨clause7_real_letter_count (by decide), clause7_real_record_count 2⟩

/-- **The real programme's code is prefix-free.** -/
example : PrefixFree (teleportTypeCode 2 1) :=
  clause7_real_message_prefix_free (by decide)

/-- **The real programme's messages are distinct.** -/
example {o₁ o₂ : Fin 2 × Fin 2}
    (h : teleportTypeCode 2 1 o₁ = teleportTypeCode 2 1 o₂) : o₁ = o₂ :=
  clause7_real_message_injective (by decide) h

/-- **The real prefix-free redundant code.**  The redundancy factor multiplies
the transmitted width, and the code is prefix-free. -/
example (m : Fin (2 ^ 2)) : (redundantFixedWidth 2 2 m).length = 2 * 2 := by
  exact clause7_redundant_code_length m

example : PrefixFree (redundantFixedWidth 2 2) :=
  clause7_redundant_code_prefix_free (by decide)

/-- **The fixed bit-repetition is not prefix-free.**  The letter count does not
apply to it, which is the boundary of the redundancy amplification. -/
example : ¬ PrefixFree frozenRedundantWords :=
  clause7_frozen_redundant_not_prefix_free

/-- **The redundancy degrades the guessing bound in terms of the transmitted
bits.** -/
example : (2 : ℝ) ^ 2 * (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (2 * 2) * (1 / 4 : ℝ) :=
  clause7_redundant_bound_degrades (by decide)

/-- **The refined endpoint contracts are established.** -/
example : True := by
  have _ := Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementNetworkRefined.clause6_endpoint
  have _ := Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementNetworkRefined.clause7_endpoint
  trivial

end MeasurementNetworkLOCCRegression
end QatlibTests
