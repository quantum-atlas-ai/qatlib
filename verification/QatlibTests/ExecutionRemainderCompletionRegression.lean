/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.StoppingJointDefs
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStreamDefs
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.NativeHybridExecution
public import QatlibTests.ExecutionRemainderCompletionCoreRegression
public import Qatlib.Concepts.MixedInstrument.ClockBridge.HybridFiniteStream
public import Qatlib.Concepts.MixedInstrument.ClockBridge.ExecutionRemainder
public import Qatlib.Concepts.MixedInstrument.ClockBridge.ExecutionRemainderDefs

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding
open QatlibTests.ExecutionRemainderCompletionCoreRegression.NativeHybridCallReturnRegression
open QatlibTests.ExecutionRemainderCompletionCoreRegression
open Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridLeaf
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
open Qatlib.Concepts.AdversaryBounds.AdvDuality.NativeHybridCallReturn
open Qatlib.Concepts.ClassicalTape.FairCoinTape
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.MixedInstrument.ClockBridge.HybridFiniteStream

/-! Strict construction consumers now belong to the published Frozen dependency.
This compatibility entry preserves the former Dev test module and its retained imports.

The strict consumers of the finite-fair-stream scheduler are added below. -/
set_option autoImplicit false

namespace QatlibTests

namespace ExecutionRemainderCompletionRegression

open scoped ENNReal

/-! ## The concrete native call -/

/-- A native program that reads one fair bit, keeps it in its machine state,
takes one deterministic step and then halts.

With fuel `1` the program suspends on fuel before it reaches the halt; with
fuel `3` it halts and returns the bit it read. -/
def bitReader : NativeTape.Program (Option Bool) (ℕ × Bool) :=
  fun q _ => match q with
    | (0, _) => .coin (fun b => ((1, b), .move .left))
    | (1, b) => .det (2, b) (.move .left)
    | _ => .halt

/-- A native program that never halts. -/
def loopForever : NativeTape.Program (Option Bool) (ℕ × Bool) :=
  fun q _ => .det q (.move .left)

/-- The decoder reads the bit that the native side kept in its machine state. -/
def readBit (cfg : Turing.TM0.Cfg (Option Bool) (ℕ × Bool)) : Option Bool :=
  some cfg.q.2

/-- The quantum continuation that a returned value selects: the Pauli-X gate for
the bit `true` and the identity gate for the bit `false`. -/
noncomputable def continuation (b : Bool) : HybridProgram 2 Unit :=
  .step (.gate (if b then Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX else 1)) (.ret ())

/-- The concrete call/return: one native call that reads one fair bit out of
its finite fair stream and returns it to the quantum side.

The return channel carries one classical bit per returned value. -/
noncomputable def call (program : NativeTape.Program (Option Bool) (ℕ × Bool)) (budget : ℕ)
    (bits : List Bool) : ReturnCall (Option Bool) (ℕ × Bool) 2 Unit Bool :=
  { program := program
    budget := budget
    bits := bits
    config := ⟨(0, false), Turing.Tape.mk₁ []⟩
    decode := readBit
    next := continuation
    decodeWidth := fun _ => 1 }

/-- The halted run of `bitReader` on the fair bit `b`: it halts, it returns the
bit it read, and it leaves no fair bit unread. -/
theorem bitReader_run (b : Bool) :
    (NativeTape.run bitReader 3 [b] ⟨(0, false), Turing.Tape.mk₁ []⟩).stop = .halted ∧
    (NativeTape.run bitReader 3 [b] ⟨(0, false), Turing.Tape.mk₁ []⟩).cfg.q.2 = b ∧
    (NativeTape.run bitReader 3 [b] ⟨(0, false), Turing.Tape.mk₁ []⟩).unread = [] := by
  simp [NativeTape.run, NativeTape.advance, TM0StmtApply, bitReader, Turing.Tape.move,
    Turing.Tape.mk₁, Turing.Tape.mk₂, NativeTape.Result.prepend]

/-- The fuel-suspended run of `bitReader`: it executes one instruction, it reads
one fresh fair bit, and it leaves no fair bit unread. -/
theorem bitReader_suspend :
    (NativeTape.run bitReader 1 [true] ⟨(0, false), Turing.Tape.mk₁ []⟩).stop = .fuel ∧
    (NativeTape.run bitReader 1 [true] ⟨(0, false), Turing.Tape.mk₁ []⟩).cfg.q.2 = true ∧
    (NativeTape.run bitReader 1 [true] ⟨(0, false), Turing.Tape.mk₁ []⟩).unread = [] ∧
    (NativeTape.run bitReader 1 [true] ⟨(0, false), Turing.Tape.mk₁ []⟩).steps = 1 ∧
    (NativeTape.run bitReader 1 [true] ⟨(0, false), Turing.Tape.mk₁ []⟩).bits.length = 1 := by
  simp [NativeTape.run, NativeTape.advance, TM0StmtApply, bitReader, Turing.Tape.move,
    Turing.Tape.mk₁, Turing.Tape.mk₂, NativeTape.Result.prepend, NativeTape.Result.steps,
    NativeTape.Result.bits]

/-- A bounded run of a program that never halts only ever suspends. -/
theorem loopForever_run :
    (NativeTape.run loopForever 4 [true] ⟨(0, false), Turing.Tape.mk₁ []⟩).stop = .fuel := by
  simp [NativeTape.run, NativeTape.advance, TM0StmtApply, loopForever, Turing.Tape.move,
    Turing.Tape.mk₁, Turing.Tape.mk₂, NativeTape.Result.prepend]

/-! ## Two returned values trigger two different quantum post-states -/

/-- The Pauli-X gate is not the identity gate, so the two continuations really
act differently on the unknown input. -/
theorem pauliX_ne_one :
    (1 : Operator 2) * Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX ≠ (1 : Operator 2) * 1 := by
  intro h
  have hh := congrArg (fun M : Operator 2 => M 0 1) h
  have h0 : (Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX) 0 1 = 1 := by
    simp [Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate, Matrix.reindex_apply, boolEquivFin2, PauliX, permMatrix]
  have h1 : (1 : Operator 2) 0 1 = 0 := by
    simp
  simp [h0, h1] at hh

/-- **Two returned values trigger two different quantum post-states.**

The call reads one fair bit out of its finite fair stream and returns it. The
bit `true` selects the Pauli-X continuation and the bit `false` selects the
identity continuation; the two scheduled runs reach two different quantum
leaves, and the operators of those leaves -- the quantum post-states of the
unknown input -- differ. -/
theorem two_return_values_two_post_states :
    ∃ (t₁ t₂ : HybridLeaf 2 Unit),
      Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call bitReader 3 [true]) (1 : Operator 2)
        = .returned (call bitReader 3 [true]).native true t₁ ∧
      Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call bitReader 3 [false]) (1 : Operator 2)
        = .returned (call bitReader 3 [false]).native false t₂ ∧
      t₁.operator ≠ t₂.operator := by
  refine ⟨⟨(), (1 : Operator 2) * Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX, 0, 1, 0, [], [], [.gate]⟩,
          ⟨(), (1 : Operator 2) * 1, 0, 1, 0, [], [], [.gate]⟩, ?_, ?_, ?_⟩
  · have hrun := bitReader_run true
    have hhalt : (call bitReader 3 [true]).native.stop = .halted := by
      simp [call, ReturnCall.native, hrun]
    have hdec : (call bitReader 3 [true]).decoded (call bitReader 3 [true]).native = some true := by
      simp only [ReturnCall.decoded, ite_eq_left hhalt]
      simp [call, ReturnCall.native, hrun, readBit]
    have hexec : Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.execStream (1 : Operator 2) ((call bitReader 3 [true]).next true)
        (call bitReader 3 [true]).native.unread
        = some ⟨(), (1 : Operator 2) * Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX, 0, 1, 0, [], [], [.gate]⟩ := by
      simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.execStream, call, continuation, HybridLeaf.quantum]
    show Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf (call bitReader 3 [true]) (1 : Operator 2) (call bitReader 3 [true]).native
      = .returned (call bitReader 3 [true]).native true
        ⟨(), (1 : Operator 2) * Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX, 0, 1, 0, [], [], [.gate]⟩
    simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf, hdec, hexec]
  · have hrun := bitReader_run false
    have hhalt : (call bitReader 3 [false]).native.stop = .halted := by
      simp [call, ReturnCall.native, hrun]
    have hdec : (call bitReader 3 [false]).decoded (call bitReader 3 [false]).native = some false := by
      simp only [ReturnCall.decoded, ite_eq_left hhalt]
      simp [call, ReturnCall.native, hrun, readBit]
    have hexec : Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.execStream (1 : Operator 2) ((call bitReader 3 [false]).next false)
        (call bitReader 3 [false]).native.unread
        = some ⟨(), (1 : Operator 2) * 1, 0, 1, 0, [], [], [.gate]⟩ := by
      simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.execStream, call, continuation, HybridLeaf.quantum]
    show Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf (call bitReader 3 [false]) (1 : Operator 2) (call bitReader 3 [false]).native
      = .returned (call bitReader 3 [false]).native false
        ⟨(), (1 : Operator 2) * 1, 0, 1, 0, [], [], [.gate]⟩
    simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf, hdec, hexec]
  · intro h
    have hh := congrArg (fun M : Operator 2 => M 0 1) h
    have h0 : (Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX) 0 1 = 1 := by
      simp [Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate, Matrix.reindex_apply, boolEquivFin2, PauliX, permMatrix]
    have h1 : (1 : Operator 2) 0 1 = 0 := by
      simp
    simp [h0, h1] at hh

/-! ## A segmented run of one finite fair stream equals the whole run -/

/-- **A segmented run of one finite fair stream equals the whole run.**

The native side of the call suspends on fuel after one instruction. Continuing
it with two further instructions gives exactly the whole run of the same call
with fuel three: the same quantum leaf, because both read the same finite fair
stream. -/
theorem segmented_resume_equals_whole :
    Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleResume (call bitReader 1 [true]) (1 : Operator 2) 2
      = Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call bitReader 3 [true]) (1 : Operator 2) ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleResume (call bitReader 1 [true]) (1 : Operator 2) 2)
      = .returned (call bitReader 3 [true]).native true
        ⟨(), (1 : Operator 2) * Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX, 0, 1, 0, [], [], [.gate]⟩ := by
  have hresume : Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleResume (call bitReader 1 [true]) (1 : Operator 2) 2
      = Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule { (call bitReader 1 [true]) with budget := 3 } (1 : Operator 2) :=
    schedule_resume_eq_whole _ _ _
  have hwhole : Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule { (call bitReader 1 [true]) with budget := 3 } (1 : Operator 2)
      = Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call bitReader 3 [true]) (1 : Operator 2) := by
    rfl
  have hleaf : Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call bitReader 3 [true]) (1 : Operator 2)
      = .returned (call bitReader 3 [true]).native true
        ⟨(), (1 : Operator 2) * Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX, 0, 1, 0, [], [], [.gate]⟩ := by
    have hrun := bitReader_run true
    have hhalt : (call bitReader 3 [true]).native.stop = .halted := by
      simp [call, ReturnCall.native, hrun]
    have hdec : (call bitReader 3 [true]).decoded (call bitReader 3 [true]).native = some true := by
      simp only [ReturnCall.decoded, ite_eq_left hhalt]
      simp [call, ReturnCall.native, hrun, readBit]
    have hexec : Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.execStream (1 : Operator 2) ((call bitReader 3 [true]).next true)
        (call bitReader 3 [true]).native.unread
        = some ⟨(), (1 : Operator 2) * Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX, 0, 1, 0, [], [], [.gate]⟩ := by
      simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.execStream, call, continuation, HybridLeaf.quantum]
    show Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf (call bitReader 3 [true]) (1 : Operator 2) (call bitReader 3 [true]).native
      = .returned (call bitReader 3 [true]).native true
        ⟨(), (1 : Operator 2) * Qatlib.Concepts.GateVocabulary.GateVocab.toFinGate PauliX, 0, 1, 0, [], [], [.gate]⟩
    simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf, hdec, hexec]
  refine ⟨hresume.trans hwhole, ?_⟩
  exact hleaf

/-! ## One run bills the pending outcome, the decoding, the CPU and the space -/

/-- **A pending run bills the pending outcome, the input decoding, the native
CPU time and the peak workspaces of that same run.**

The call with one instruction of fuel suspends on fuel, so the quantum stage
never runs: the quantum constructor counts and the return channel are zero,
because nothing was returned to the quantum side. The native instruction count,
the native fresh-bit count, the native CPU time and the peak native workspace
are the ones of the very run that suspended, and the quantum workspace is the
one of the quantum side of that same run. -/
theorem pending_run_bills_one_run :
    Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call bitReader 1 [true]) (1 : Operator 2) = .pendingNative (call bitReader 1 [true]).native ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call bitReader 1 [true]) (1 : Operator 2)).nativeSteps = 1 ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call bitReader 1 [true]) (1 : Operator 2)).nativeBits = 1 ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call bitReader 1 [true]) (1 : Operator 2)).nativeCpu
      = nativeCpuTime bitReader (call bitReader 1 [true]).native ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call bitReader 1 [true]) (1 : Operator 2)).nativeSpace
      = nativePeakSpace bitReader (call bitReader 1 [true]).native ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call bitReader 1 [true]) (1 : Operator 2)).quantumSpace = 2 ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call bitReader 1 [true]) (1 : Operator 2)).quantum = HybridCounts.zero ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call bitReader 1 [true]) (1 : Operator 2)).communication = 0 := by
  have hsusp := bitReader_suspend
  have hstop : (call bitReader 1 [true]).native.stop = .fuel := by
    simp [call, ReturnCall.native, hsusp.1]
  have hnothalt : (call bitReader 1 [true]).native.stop ≠ .halted := by
    simp [hstop]
  have hdec : (call bitReader 1 [true]).decoded (call bitReader 1 [true]).native = none := by
    simp only [ReturnCall.decoded, ite_eq_right hnothalt]
  have hsched : Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call bitReader 1 [true]) (1 : Operator 2)
      = .pendingNative (call bitReader 1 [true]).native := by
    show Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf (call bitReader 1 [true]) (1 : Operator 2) (call bitReader 1 [true]).native
      = .pendingNative (call bitReader 1 [true]).native
    simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf, hdec, hnothalt]
  have hledger := scheduleLedger_pending (call bitReader 1 [true]) (1 : Operator 2) hsched
  have hsteps : (call bitReader 1 [true]).native.steps = 1 := by
    simp [call, ReturnCall.native, hsusp.2.2.2.1]
  have hbits : (call bitReader 1 [true]).native.bits.length = 1 := by
    simp [call, ReturnCall.native, hsusp.2.2.2.2]
  refine ⟨hsched, hledger.1.trans hsteps, hledger.2.1.trans hbits, hledger.2.2.1,
    hledger.2.2.2.1, hledger.2.2.2.2.1, hledger.2.2.2.2.2.1, hledger.2.2.2.2.2.2⟩

/-- **The never outcome carries no quantum side at all.**

A native program that never halts can only suspend, so its bounded runs never
run the quantum stage: the quantum constructor counts and the return channel of
that run stay zero, and the quantum workspace is the one of the quantum side of
the same run. -/
theorem never_run_has_no_quantum_side :
    Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call loopForever 4 [true]) (1 : Operator 2)
      = .pendingNative (call loopForever 4 [true]).native ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call loopForever 4 [true]) (1 : Operator 2)).quantum = HybridCounts.zero ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call loopForever 4 [true]) (1 : Operator 2)).communication = 0 ∧
    (Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleLedger (call loopForever 4 [true]) (1 : Operator 2)).quantumSpace = 2 := by
  have hstop : (call loopForever 4 [true]).native.stop = .fuel := by
    simp [call, ReturnCall.native, loopForever_run]
  have hnothalt : (call loopForever 4 [true]).native.stop ≠ .halted := by
    simp [hstop]
  have hdec : (call loopForever 4 [true]).decoded (call loopForever 4 [true]).native = none := by
    simp only [ReturnCall.decoded, ite_eq_right hnothalt]
  have hsched : Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.schedule (call loopForever 4 [true]) (1 : Operator 2)
      = .pendingNative (call loopForever 4 [true]).native := by
    show Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf (call loopForever 4 [true]) (1 : Operator 2) (call loopForever 4 [true]).native
      = .pendingNative (call loopForever 4 [true]).native
    simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridFiniteStream.scheduleOf, hdec, hnothalt]
  have hledger := scheduleLedger_pending (call loopForever 4 [true]) (1 : Operator 2) hsched
  exact ⟨hsched, hledger.2.2.2.2.2.1, hledger.2.2.2.2.2.2, hledger.2.2.2.2.1⟩


/-! ## The S8 construction layer: the finite-bit charge and the zero-price
branch. -/


/-- **The finite-bit charge of a joint programme is an integer count of
classical steps.** -/
example {S O X : Type} [Fintype S] [Fintype X] {D E : ℕ}
    (P : Qatlib.Concepts.AdaptiveCP.BranchTrace.JointProgram S O X D E) : jointFiniteBitCharge P = Qatlib.Concepts.AdaptiveCP.BranchTrace.maxCharge P :=
  clause16_finite_bit_charge P

/-- **The zero-price branch is a branch of the family.** -/
example {S O X : Type} [Fintype S] [Fintype X] {D E : ℕ}
    (P : Qatlib.Concepts.AdaptiveCP.BranchTrace.JointProgram S O X D E) (s : S) (h : P.cost s = 0) :
    zeroPriceBranch P s ∧ P.cost s = 0 :=
  clause16_zero_price_branch P s h

#print axioms Qatlib.Concepts.MixedInstrument.ClockBridge.clause16_finite_bit_charge
end ExecutionRemainderCompletionRegression

end QatlibTests
