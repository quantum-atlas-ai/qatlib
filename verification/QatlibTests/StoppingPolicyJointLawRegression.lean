/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.StoppingJointDefs
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.MixedInstrument.ClockBridge.StoppingJoint
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.Stopping
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.StoppingReference
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.InstrumentLoopConsumers
public import Qatlib.Concepts.StoppingCore.InterruptBridge.QuerySpaceExtensions
public import QatlibTests.StoppingPolicyCoreRegression

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding
open QatlibTests.StoppingPolicyCoreRegression.Tests.StoppingPolicyJointLawRegression
open QatlibTests.StoppingPolicyCoreRegression
open Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.ZeroCostLimit.FirstHitMass
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.FairFeedback
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridLeaf
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.QueryComplexity.DegreeMethod.StoppingReference
open Qatlib.Concepts.SpectralReadout.PhaseReadout Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.QueryComplexity.DegreeMethod

/-!
# Strict regression for the joint first-stop construction

This file is the strict regression consumer of the construction
`Qatlib.Concepts.MixedInstrument.ClockBridge.StoppingJoint`.

The strict consumers of the *classical* first-stop transport stay in
`QatlibTests.StoppingPolicyCoreRegression`, which
this file keeps importing.  The consumers added here are the ones the present
construction actually adds: they exercise the **joint** execution in which the
classical path, the charge paid on that path and the quantum result recorded at
that same stop are one random experiment.

* The `never` semantics: a genuinely zero-charge program whose never mass is
  positive (the canonical Zeno loop), a zero-charge program with a provable exit
  (the countdown), the external entangled reference carried through the joint
  execution, and the pending boundary of the truncated joint law.
* The event interface: the unnormalized output of a general result/charge event
  is completely positive, its trace is the event probability, a zero-mass event
  has a zero branch, and a **nontrivial downstream measurement** distinguishes
  two retained states that agree on their scalar trace.
* The real fair-bit decoder as the classical kernel of a joint program: the
  charge ledger is the actual number of fair bits read and the truncated tail is
  exactly the frozen geometric tail, so error and cost are consumed together.

The consumers live in their own namespace and never shadow a frozen name.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Tests.StoppingPolicyJointLawRegression

open scoped ENNReal BigOperators

/-! ## Shared instruments, gates and programs -/

/-- The computational-basis measurement of a qubit: the instrument used by the
consumers below. -/
noncomputable def basisInstrument : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument (D := 2)

/-- The **transposition** of the two basis states of `Fin 2`. -/
def swapFin2 : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0

/-- The transposition is an involution. -/
theorem swapFin2_involutive : Function.Involutive swapFin2 := by
  intro i
  fin_cases i <;> rfl

/-- The **bit-flip gate** on `Fin 2`, as a permutation matrix.  It is the
`Fin 2` counterpart of the frozen Pauli-X gate. -/
noncomputable def swapGate : Matrix (Fin 2) (Fin 2) ℂ :=
  permMatrix swapFin2

/-- The bit-flip gate is unitary. -/
theorem swapGate_unitary : swapGate ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  permMatrix_unitary swapFin2_involutive

/-- The bit-flip **channel**: the quantum channel that flips the qubit. -/
noncomputable def swapChannel : Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel 2 2 :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.unitaryInstrument swapGate swapGate_unitary).forget

/-- The bit-flip channel acts as conjugation by the bit-flip gate. -/
theorem swapChannel_apply (ρ : Operator 2) :
    swapChannel.map ρ = Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch swapGate ρ := by
  simp [swapChannel, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply, Qatlib.Concepts.AdaptiveCP.BranchTrace.unitaryInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches]

/-- The **canonical zero-charge Zeno loop** as a joint program: its classical
kernel never halts, so the whole mass stays in `never` and no zero-cost path is
dropped. -/
noncomputable def zenoJointProgram (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.JointProgram PUnit PUnit (Fin 2) 2 2 where
  next := zenoNext
  cost := zenoCharge
  channel := fun _ => Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 2
  instrument := I

/-- The **zero-charge countdown** as a joint program: it halts after two macro
steps, so its exit is provable without assuming termination. -/
noncomputable def countdownJointProgram (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.JointProgram Bool Unit (Fin 2) 2 2 where
  next := Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext
  cost := fun _ => 0
  channel := fun _ => Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 2
  instrument := I

/-! ## Never semantics, provable exit, external reference and pending boundary -/

/-- **The zero-charge Zeno loop keeps its whole mass in `never`.**  The joint
construction does not drop the zero-cost path: the never mass of the joint
program is exactly the never mass of the very same real path kernel, and it is
positive. -/
theorem zeno_joint_never_mass (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.jointNeverMass (zenoJointProgram I) (.inr PUnit.unit) = 1 := by
  show (⨅ fuel : ℕ, pendingMass zenoNext (.inr PUnit.unit) fuel) = 1
  simp only [Qatlib.Concepts.StoppingCore.InterruptBridge.pendingMass_zeno]
  simp

/-- **The zero-charge countdown has a provable exit.**  Its never mass is zero:
the frozen zero-countdown consumer shows that it has halted with the whole mass
by macro step two, so the joint construction records no residual never mass. -/
theorem countdown_joint_never_mass (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.jointNeverMass (countdownJointProgram I) (.inr true) = 0 := by
  show (⨅ fuel : ℕ, pendingMass Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext
      (.inr true) fuel) = 0
  refine le_antisymm ?_ bot_le
  show (⨅ fuel : ℕ, pendingMass Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext
      (.inr true) fuel) ≤ 0
  have h2 : pendingMass Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext (.inr true) 2 = 0 :=
    clause14_zero_countdown_pending
  rw [← sInf_range]
  have hle : (⨅ fuel : ℕ, pendingMass Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext
        (.inr true) fuel)
      ≤ pendingMass Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext (.inr true) 2 :=
    iInf_le _ 2
  rw [h2] at hle
  exact hle

/-- **The pending boundary of the truncated joint law.**  The halted mass and the
pending mass of the very same kernel add up to one: nothing is dropped and no
termination is assumed. -/
theorem pending_boundary (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    (∑' o : Unit, ∑' k : ℕ, Qatlib.Concepts.AdaptiveCP.BranchTrace.jointClassicalMass (countdownJointProgram I) 2 (.inr true) o k)
        + Qatlib.Concepts.AdaptiveCP.BranchTrace.jointPendingMass (countdownJointProgram I) 2 (.inr true) = 1 := by
  exact jointTruncationLaw (countdownJointProgram I) 2 (.inr true)

/-- **The external entangled reference is carried through the joint execution.**
The reference-expanded first-stop branch of the zero-charge countdown has the
same trace as the branch read on the memory marginal of the joint input. -/
theorem reference_carried_through (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.jointStopMap (countdownJointProgram I) 2 (.inr true) () 0 0) ρ)
      = Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.jointStopMap (countdownJointProgram I) 2 (.inr true) () 0 0
          (Qatlib.Concepts.AdaptiveCP.BranchTrace.jointMemoryMarginal 2 2 ρ)) := by
  exact jointReferenceStopMap_trace (countdownJointProgram I) 2 (.inr true) () 0 0 2 ρ

/-- **The charge is a label, not a probability multiplier.**  On the zero-charge
countdown the charge layer of the joint law carries exactly the classical
first-stop mass of the real path kernel. -/
theorem charge_is_a_label (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2)
    (ρ : Operator 2) (hρ : IsDensityOperator ρ) :
    (∑ x : Fin 2, Qatlib.Concepts.AdaptiveCP.BranchTrace.jointProb (countdownJointProgram I) ρ 2 (.inr true) () x 0)
      = (Qatlib.Concepts.AdaptiveCP.BranchTrace.jointClassicalMass (countdownJointProgram I) 2 (.inr true) () 0).toReal := by
  exact jointProb_charge_layer (countdownJointProgram I) 2 (.inr true) () 0 ρ hρ

/-- A joint program that pays one charge per attempt. -/
noncomputable def unitChargeJointProgram (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.JointProgram Bool Unit (Fin 2) 2 2 where
  next := Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext
  cost := fun _ => 1
  channel := fun _ => Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 2
  instrument := I

/-- **The checkable non-Zeno condition of the joint program.**  The charge ledger
of the joint program is the ledger the frozen checkable condition reads: it
passes the check exactly when every running state pays a positive charge.  This
is the checkable side of the never-semantics endpoint, next to the explicit
`never` side. -/
theorem checkable_non_zeno (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.StoppingCore.InterruptBridge.nonZenoCheck (unitChargeJointProgram I).cost = true := by
  rw [jointNonZenoCheck_iff]
  intro s
  simp [unitChargeJointProgram]

/-- **Under the checkable condition the joint first-stop mass is stable.**  The
classical mass of a joint label no longer depends on the truncation: it is the
stable first-stop mass of the very same real path kernel. -/
theorem charge_stability (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.jointClassicalMass (unitChargeJointProgram I) 2 (.inr true) () 1
      = weightedHaltJoint (unitChargeJointProgram I).next
          (unitChargeJointProgram I).cost (.inr true) () 1 := by
  exact jointClassicalMass_stable_of_positive_charge (unitChargeJointProgram I)
    (fun s => by simp [unitChargeJointProgram]) 2 (.inr true) () 1 (by decide)

/-- **The joint first-stop mass converges to the macro-time limit.**  As the
truncation grows the joint construction inherits the frozen legal limit instead
of replacing it with a weaker statement. -/
theorem legal_limit (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Filter.Tendsto
        (fun fuel => Qatlib.Concepts.AdaptiveCP.BranchTrace.jointClassicalMass (countdownJointProgram I) fuel (.inr true) () 0)
        Filter.atTop
        (nhds (Qatlib.Concepts.ZeroCostLimit.FirstHitMass.haltMass (countdownJointProgram I).next
          (countdownJointProgram I).cost (.inr true) () 0)) := by
  apply jointClassicalMass_tendsto (countdownJointProgram I) (.inr true) () 0
  show 0 < ⨆ fuel : ℕ, weightedRunFor (countdownJointProgram I).next
    (countdownJointProgram I).cost fuel (.inr true) (.inl (), 0)
  have h3 : weightedRunFor (countdownJointProgram I).next (countdownJointProgram I).cost 2
      (.inr true) (.inl (), 0) = 1 := clause14_zero_countdown_mass
  have h4 : 0 < weightedRunFor (countdownJointProgram I).next
      (countdownJointProgram I).cost 2 (.inr true) (.inl (), 0) := by
    rw [h3]
    simp
  have hbound : BddAbove (Set.range (fun fuel => weightedRunFor (countdownJointProgram I).next
      (countdownJointProgram I).cost fuel (.inr true) (.inl (), 0))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨fuel, rfl⟩
    exact PMF.coe_le_one _ _
  exact lt_of_lt_of_le h4
    (le_ciSup (f := fun fuel => weightedRunFor (countdownJointProgram I).next
      (countdownJointProgram I).cost fuel (.inr true) (.inl (), 0)) hbound 2)

/-- **The quantum truncation law.**  On the zero-charge countdown the total
joint quantum probability of the truncated execution and the pending mass of the
very same kernel split the unit mass: the quantum output, the charge label and
the residual pending mass are one law. -/
theorem quantum_truncation (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) (ρ : Operator 2)
    (hρ : IsDensityOperator ρ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.jointTotalProb (countdownJointProgram I) ρ 2 (.inr true)
      + (Qatlib.Concepts.AdaptiveCP.BranchTrace.jointPendingMass (countdownJointProgram I) 2 (.inr true)).toReal = 1 := by
  exact jointTotalProb_truncation (countdownJointProgram I) ρ 2 (.inr true) hρ

/-! ## The event interface and a nontrivial downstream measurement -/

/-- The general result/charge event used below: the joint labels whose
instrument result is `1`. -/
def trueEvent : (Unit × Fin 2 × ℕ) → Prop := fun l => l.2 = 1

instance trueEventDecidable : DecidablePred trueEvent := fun l => by
  unfold trueEvent
  infer_instance

/-- **The event map of a general event is completely positive.** -/
theorem event_cp (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive (Qatlib.Concepts.AdaptiveCP.BranchTrace.jointEventMap (countdownJointProgram I) 2 (.inr true) trueEvent) := by
  exact jointEventMap_cp (countdownJointProgram I) 2 (.inr true) trueEvent

/-- **The trace of the event map is the event probability.**  The unnormalized
first-stop output of a general result and charge event has exactly the
probability of that very event as its trace. -/
theorem event_trace (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) (ρ : Operator 2)
    (hρ : IsDensityOperator ρ) :
    Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.jointEventMap (countdownJointProgram I) 2 (.inr true) trueEvent ρ)
      = ((Qatlib.Concepts.AdaptiveCP.BranchTrace.jointEventProb (countdownJointProgram I) ρ 2 (.inr true) trueEvent : ℝ) : ℂ) := by
  exact jointEventMap_trace (countdownJointProgram I) 2 (.inr true) trueEvent ρ hρ

/-- **A zero-mass event has a zero branch.**  No division by zero is hidden
anywhere: the unnormalized output of an event of zero probability is the zero
operator. -/
theorem zero_mass_event (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) (ρ : Operator 2)
    (hρ : IsDensityOperator ρ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.jointEventProb (countdownJointProgram I) ρ 2 (.inr true) trueEvent = 0 →
      Qatlib.Concepts.AdaptiveCP.BranchTrace.jointEventMap (countdownJointProgram I) 2 (.inr true) trueEvent ρ = 0 := by
  exact jointEventMap_zero_of_prob_zero (countdownJointProgram I) 2 (.inr true) trueEvent ρ hρ

/-- The **maximally mixed qubit**: equal diagonal entries, so the two measurement
branches of it carry the same scalar trace. -/
noncomputable def halfMix : Operator 2 := Matrix.diagonal (fun _ => (1 / 2 : ℂ))

/-- The retained branch of the basis instrument for the outcome `i` keeps only
the `i`-th diagonal entry of the input. -/
theorem basisBranch_apply (i : Fin 2) (ρ : Operator 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument.branch i ρ = Matrix.diagonal fun j => if j = i then ρ i i else 0 := by
  exact Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_projector_apply i ρ

/-- **A nontrivial downstream measurement distinguishes two retained states that
agree on their scalar trace.**  The two branches of the basis instrument have
the same trace on the maximally mixed qubit, so a consumer that only compared
traces could not tell them apart; the downstream basis measurement does tell
them apart. -/
theorem downstream_measurement_distinguishes :
    Matrix.trace (basisInstrument.branch 0 halfMix)
        = Matrix.trace (basisInstrument.branch 1 halfMix) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb basisInstrument (basisInstrument.branch 0 halfMix) 0
        = 1 / 2 ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb basisInstrument (basisInstrument.branch 1 halfMix) 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [basisInstrument]
    rw [basisBranch_apply, basisBranch_apply, Matrix.trace_diagonal, Matrix.trace_diagonal]
    simp [halfMix]
  · simp only [basisInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb_projective]
    rw [basisBranch_apply]
    simp [halfMix]
  · simp only [basisInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb_projective]
    rw [basisBranch_apply]
    simp [halfMix]

/-! ## The real fair-bit decoder as a joint program -/

/-- **The joint program that reads real fair bits.**  Its classical kernel is the
frozen finite-coin decoder and its charge ledger is the number of fair bits one
attempt actually reads. -/
theorem fair_bit_kernel_and_cost (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram 3 5 I).next () = finiteCoinNext 3 5 () ∧
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram 3 5 I).cost () = 3 := by
  exact ⟨fairBitProgram_next 3 5 I, fairBitProgram_cost 3 5 I⟩

/-- **The truncated tail of the fair-bit joint program is the frozen geometric
tail.**  The mass that is still pending after `fuel` attempts is exactly the
tail the frozen finite-coin execution proves, so the truncation error and the
paid charge are read off the same execution. -/
theorem fair_bit_truncated_tail (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.jointPendingMass (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram 3 5 I) 2 (.inr ()) = coinRejectMass 3 5 ^ 2 ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.jointPendingMass (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram 3 5 I) 2 (.inr ()) = (3 / 8 : ℝ≥0∞) ^ 2 := by
  refine ⟨jointPendingMass_fairBit 3 5 (by decide) 2 I, ?_⟩
  rw [jointPendingMass_fairBit 3 5 (by decide) 2 I]
  norm_num [coinRejectMass]

/-- **The never mass of the fair-bit joint program is the frozen never mass.**
The fair-bit decoder halts with probability one, so the joint construction keeps
no residual never mass for it. -/
theorem fair_bit_never_mass (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.jointNeverMass (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram 3 5 I) (.inr ())
      = nonterminationMass (finiteCoinNext 3 5) (.inr ()) := by
  rfl

/-- **The paid charge of the fair-bit joint program is a bounded resource.**
After `fuel` attempts of the real fair-bit decoder the paid charge is at most
`fuel * k` fair bits, so the charge label of the truncated joint law is a
finite-precision quantity and not a free parameter. -/
theorem charge_bound (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) (fuel : ℕ) (c : ℕ)
    (hc : fuel * 3 < c) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.jointClassicalMass (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram 3 5 I) fuel (.inr ()) (0 : Fin 5) c = 0 := by
  exact fairBit_joint_charge_bound 3 5 I fuel (.inr ()) 0 c hc

/-- **The effective quantum operation of the truncated fair-bit execution loses
exactly the frozen geometric tail.**  The joint error of that execution is read
off the same proven tail that bounds the paid charge. -/
theorem effective_error (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2) (ρ : Operator 2)
    (hρ : IsDensityOperator ρ) (fuel : ℕ) :
    1 - Qatlib.Concepts.AdaptiveCP.BranchTrace.jointTotalProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.fairBitProgram 3 5 I) ρ fuel (.inr ())
      = (coinRejectMass 3 5 ^ fuel).toReal := by
  rw [fairBit_effective_error 3 5 I ρ hρ fuel]
  rw [jointPendingMass_fairBit 3 5 (by decide) fuel I]

end Tests.StoppingPolicyJointLawRegression

/-!
## Strict regression for the stopping continuation

The block below is a strict consumer of the stopping-continuation
construction.  It checks the *applicability boundary* on concrete data: the
zero-cost witness really violates the checkable positive-cost condition, and the
actual finite macro execution of that witness really never reaches a halt
configuration.
-/
namespace QatlibTests.StoppingPolicyJointLawRegression.Refined
open Matrix
open scoped BigOperators Classical
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution

/-- The zero-cost self-loop is *not* inside the positive-support model. -/
theorem toy_zero_cost_violates_positive_cost :
    ¬ PositiveReceiptCost (O := Unit) (zeroCostLoop (O := Unit) ()) := by
  exact clause14_zero_cost_loop_violates_positive_cost Unit ()

/-- Under the actual finite macro execution the zero-cost witness keeps all of
its mass on the running configuration, so it never halts. -/
theorem toy_zero_cost_never_halts :
    branchCostRun (zeroCostLoop (O := Unit) ()) 3 ((.inr () : Unit ⊕ Unit))
      ((.inr () : Unit ⊕ Unit), 0) = 1 := by
  exact clause14_zero_cost_loop_never_halts 3 ()

end QatlibTests.StoppingPolicyJointLawRegression.Refined
/-! The new consumers use the step-by-step Born-driven instrument directly, with
the charge and the retained state coming from the same execution. -/
namespace Tests.StoppingReference
open scoped Classical ComplexOrder BigOperators ENNReal
noncomputable section

def zI : Unit→Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2 := fun _ => Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument
def zDest (_ : Unit) (l : Fin 2) : Unit⊕Unit := if l=0 then .inl () else .inr ()
def zeroPrice {L : Type} (_ : Unit) (_ : L) : ℕ := 0
def basis (i : Fin 2) : Operator 2 := Projector {i}

theorem basis_density (i : Fin 2) : IsDensityOperator (basis i) := by
  constructor
  · have h := Matrix.posSemidef_conjTranspose_mul_self (Projector ({i} : Finset (Fin 2)))
    simpa only [projector_conjTranspose,projector_mul_self,basis] using h
  · simp [basis,Projector,Matrix.trace_diagonal]

theorem z_one (A : Operator 2) :
    finiteHaltEvent zI zDest zeroPrice 1 () (fun _ => True) A = Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument.branch 0 A := by
  simp [finiteHaltEvent_succ,finiteHaltEvent_zero,zI,zDest,Fin.sum_univ_two]

theorem z_state_dependent :
    (Matrix.trace (finiteHaltEvent zI zDest zeroPrice 1 () (fun _ => True) (basis 0))).re=1 ∧
    (Matrix.trace (finiteHaltEvent zI zDest zeroPrice 1 () (fun _ => True) (basis 1))).re=0 := by
  simp only [z_one]
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument (basis 0) 0=1 ∧
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb Qatlib.Concepts.AdaptiveCP.BranchTrace.projectiveInstrument (basis 1) 0=0
  norm_num [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb_projective,basis,Projector]

theorem zero_check_fails : Qatlib.Concepts.StoppingCore.InterruptBridge.nonZenoCheck (fun _ : Unit => 0)=false := by
  decide

theorem positive_check_holds : Qatlib.Concepts.StoppingCore.InterruptBridge.nonZenoCheck (fun _ : Unit => 2)=true := by
  decide

theorem quantum_zeno (ρ : ClockDensity 2) :
    @generalNeverMass ((Unit×ClockDensity 2)×ℕ) ((Unit×ClockDensity 2)×ℕ)
      (receiptMacroNext (mixedNext zI (fun _ _ => .inr ()) zeroPrice)) (.inr (((),ρ),0))=1 :=
  quantum_never_loop zI (fun _ _ => ()) zeroPrice () ρ

theorem fair_two (A : Operator 2) :
    finiteHaltEvent (fun _ => fairFlipLoopInstrument) retryDest zeroPrice 2 () (fun _ => True) A =
      (1/2:ℂ) • A + (1/4:ℂ) • (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX*A*Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) := by
  rw [retry_finite_map]
  simp [loopPartialMap,Finset.sum_range_succ,loopHaltAt_apply,loopContinueMap,
    fairFlip_branch_true,fairFlip_branch_false,smul_smul]
  norm_num

theorem fair_two_mass :
    (Matrix.trace (finiteHaltEvent (fun _ => fairFlipLoopInstrument) retryDest zeroPrice
      2 () (fun _ => True) (basis 0))).re=3/4 := by
  rw [fair_two]
  norm_num [basis,Projector,Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,
    Matrix.smul_apply,Matrix.add_apply,Qatlib.Concepts.ChannelTheory.Stinespring.pauliX,Matrix.vecMul,dotProduct]

/-- The real two-step halt mass at price zero is nonzero; the old diagonal
slice with fuel = charge = 0 is still 0. -/
theorem zero_price_not_cost_diagonal :
    mixedHaltMap (fun _ : Unit => fairFlipLoopInstrument) retryDest zeroPrice 0 () () 0 (basis 0)=0 ∧
    (Matrix.trace (finiteHaltEvent (fun _ => fairFlipLoopInstrument) retryDest zeroPrice
      2 () (fun _ => True) (basis 0))).re=3/4 :=
  ⟨rfl,fair_two_mass⟩

theorem fair_infinite (A : Operator 2) :
    haltEventLimit (fun _ => fairFlipLoopInstrument) retryDest zeroPrice () (fun _ => True) A =
      (2/3:ℂ) • A + (1/3:ℂ) • (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX*A*Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) := by
  rw [retry_limit_map]
  exact instrument_loop_fair_flip_actual_channel_consumer.2.1 A

theorem fair_event_law (ρ : ClockDensity 2) :
    ENNReal.ofReal ((Matrix.trace ((2/3:ℂ) • ρ.val + (1/3:ℂ) • (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX*ρ.val*Qatlib.Concepts.ChannelTheory.Stinespring.pauliX))).re) =
      CostedLaw.event (quantumReceiptLaw (fun _ => fairFlipLoopInstrument) retryDest zeroPrice () ρ)
        (optionEvent (fun _ => True)) := by
  have h := haltEventLimit_probability (fun _ => fairFlipLoopInstrument) retryDest zeroPrice () ρ
    (fun _ => True)
  simpa only [fair_infinite] using h

theorem pending_initial (ρ : Operator 2) : finiteEventMap zI zDest zeroPrice 0 () pendingEvent ρ=ρ := by
  let : Unique (Leaf zDest 0 ()) := inferInstanceAs (Unique Unit)
  unfold finiteEventMap Qatlib.Concepts.StoppingCore.InterruptBridge.eventBranchMap
  simp only [LinearMap.sum_apply]
  simp only [leafRecord,leafResult,pendingEvent,pathInstrument,Finset.filter_true,
    Finset.univ_unique,Finset.sum_singleton]
  have hd : (default : Leaf zDest 0 ())=() := Subsingleton.elim _ _
  rw [hd]
  exact identityInstrument_branch ρ

theorem event_initial (I : Unit→Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument Bool 2 2) (price : Unit→Bool→ℕ)
    (Ev : (Unit⊕Unit)×ℕ→Prop) (ρ : Operator 2) :
    finiteEventMap I retryDest price 0 () Ev ρ = if Ev (.inr (),0) then ρ else 0 := by
  let : Unique (Leaf retryDest 0 ()) := inferInstanceAs (Unique Unit)
  unfold finiteEventMap Qatlib.Concepts.StoppingCore.InterruptBridge.eventBranchMap
  simp only [LinearMap.sum_apply,leafRecord,leafResult,leafCharge,pathInstrument]
  by_cases he : Ev (.inr (),0)
  · simp only [he,Finset.filter_true,Finset.univ_unique,Finset.sum_singleton,ite_true]
    have hd : (default : Leaf retryDest 0 ())=() := Subsingleton.elim _ _
    rw [hd]
    exact identityInstrument_branch ρ
  · simp only [he,Finset.filter_false,Finset.sum_empty,ite_false]

theorem fair_budget_accepted (ρ : Operator 2) :
    finiteEventMap (fun _ => fairFlipLoopInstrument) retryDest (fun _ _ => 1) 2 ()
      (budgetAccepted 1) ρ = (1/2:ℂ) • ρ := by
  simp [finiteEventMap_succ,event_initial,retryDest,budgetAccepted,
    LinearMap.comp_apply,fairFlip_branch_true]

theorem fair_budget_overflow (ρ : Operator 2) :
    finiteEventMap (fun _ => fairFlipLoopInstrument) retryDest (fun _ _ => 1) 2 ()
      (budgetOverflow 1) ρ = (1/4:ℂ) • (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX*ρ*Qatlib.Concepts.ChannelTheory.Stinespring.pauliX) := by
  simp [finiteEventMap_succ,event_initial,retryDest,budgetOverflow,
    LinearMap.comp_apply,fairFlip_branch_true,fairFlip_branch_false,smul_smul]
  norm_num

theorem fair_budget_pending (ρ : Operator 2) :
    finiteEventMap (fun _ => fairFlipLoopInstrument) retryDest (fun _ _ => 1) 2 ()
      pendingEvent ρ = (1/4:ℂ) • ρ := by
  simp [finiteEventMap_succ,event_initial,retryDest,pendingEvent,
    LinearMap.comp_apply,fairFlip_branch_false]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Qatlib.Concepts.ChannelTheory.Stinespring.pauliX,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Matrix.vecMul,dotProduct] <;> ring

theorem fair_physical_branch (b : Bool) : fairFlipActualBranchMap b=fairFlipLoopInstrument.branch b :=
  fairFlip_actual_branch_bridge b

theorem empty_event (ρ : ClockDensity 2) :
    finiteEventMap zI zDest zeroPrice 2 () (fun _ => False) ρ.val=0 ∧
      finitePost zI zDest zeroPrice 2 () ρ.val (fun _ => False)=0 := by
  simp [finiteEventMap,finitePost,Qatlib.Concepts.StoppingCore.InterruptBridge.eventBranchMap,
    Qatlib.Concepts.StoppingCore.InterruptBridge.normalizedPost,
    Qatlib.Concepts.StoppingCore.InterruptBridge.eventProb]

end
end Tests.StoppingReference
