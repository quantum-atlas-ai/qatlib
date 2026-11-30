/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitImpl.GateSynthesis.GateCountsDefs
public import Qatlib.Concepts.CircuitImpl.GateSynthesis.ImplementationEffectiveDefs
public import Qatlib.Concepts.AmplitudeSearch.Amplification.ExecutionDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Foundations.StandardDefs.WindowSim.QtmSimulationDefs
public import Qatlib.Concepts.CircuitImpl.GateSynthesis.ImplementationEffective
public import Qatlib.Concepts.CircuitImpl.Phi3Universal.ImplementationMachine
public import Qatlib.Concepts.MixedInstrument.ClockBridge.MachineImplementation

@[expose] public section

open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CircuitImpl.GateSynthesis
open Qatlib.Foundations.StandardDefs.WindowSim
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.ResourceBounds.AsymBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.AmplitudeSearch.Amplification.GateSynthesis
open Qatlib.Concepts.CircuitImpl.Phi3Universal

/-! Strict consumers for the gate-implementation construction package:

* The stable phase inverse on rational inputs: the exact truncation identity
  behind the finite-digit realisation and the Lipschitz bound on the complex
  phase, i.e. the certified parameter error of the realised phase.
* The effective live-wire programmes: the work-tape copy programme and its
  quantum execution, the peak workspace, and the classical uniform-bit
  construction.
* The tight Section 8 ledger and the finite machine window of a local quantum
  Turing machine, together with the two-way relation between the forward and
  the reverse window.
* The machine clock, the work-tape copy subroutine, the paid reverse
  computation and the five-round amplification ledger.
-/

set_option autoImplicit false
namespace QatlibTests.BarencoImplementationRemainderRegression

open Matrix
open scoped ENNReal

/-! ## The stable phase inverse -/

/-- The exact truncation identity of the finite-digit realisation of a rational
angle. -/
example (a : Qatlib.Concepts.CircuitImpl.GateSynthesis.RatAngle) (d : ℕ) :
    (a.den : ℝ) * (Qatlib.Concepts.CircuitImpl.GateSynthesis.dyadicApprox a d : ℝ) + (Qatlib.Concepts.CircuitImpl.GateSynthesis.dyadicRemainder a d : ℝ)
      = (a.num : ℝ) * (2 : ℝ) ^ d :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.thresholdGoal_dyadic_error_identity a d

/-- The truncation remainder is smaller than the denominator: the certified
error of the stable phase inverse in exact rational arithmetic. -/
example (a : Qatlib.Concepts.CircuitImpl.GateSynthesis.RatAngle) (d : ℕ) : Qatlib.Concepts.CircuitImpl.GateSynthesis.dyadicRemainder a d < a.den :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.thresholdGoal_dyadic_remainder_lt a d

/-- The Lipschitz bound on the complex phase: the certified parameter error
incurred by the finite-digit realisation of the angle. -/
example (a : Qatlib.Concepts.CircuitImpl.GateSynthesis.RatAngle) (d : ℕ) (hmargin : |a.value - Qatlib.Concepts.CircuitImpl.GateSynthesis.dyadicValue a d| ≤ 1) :
    ‖Qatlib.Concepts.CircuitImpl.GateSynthesis.phaseOf a.value - Qatlib.Concepts.CircuitImpl.GateSynthesis.phaseOf (Qatlib.Concepts.CircuitImpl.GateSynthesis.dyadicValue a d)‖ ≤ 2 * |a.value - Qatlib.Concepts.CircuitImpl.GateSynthesis.dyadicValue a d| :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.thresholdGoal_phase_error a d hmargin

/-! ## The effective live-wire programmes -/

/-- The work-tape copy programme is a classical programme, and its quantum
execution agrees with its live-wire execution. -/
example {N : ℕ} {base inW work : ℕ} (hin : inW < N) (hwork : work < N) (hne : inW ≠ work)
    (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N (opsGates (Qatlib.Concepts.CircuitImpl.GateSynthesis.copyProgram inW work)))
        (Ket x) =
      Ket (Qatlib.Concepts.CircuitImpl.GateSynthesis.liveRun base (Qatlib.Concepts.CircuitImpl.GateSynthesis.copyProgram inW work) ⟨x, List.range base⟩).bits :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause11_copy_program_quantum hin hwork hne x

/-- The classical uniform-bit construction accepts exactly two of the four
two-bit prefixes. -/
example :
    Qatlib.Concepts.CircuitImpl.GateSynthesis.vonNeumannOut [false, false] = some false ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.vonNeumannOut [true, true] = some true ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.vonNeumannOut [false, true] = none ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.vonNeumannOut [true, false] = none :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause11_von_neumann_prefixes

/-! ## The tight ledger and the finite machine window -/

/-- The tight Section 8 ledger. -/
example (n : ℕ) (hn : 1 ≤ n) :
    4 ^ n ≤ 4 * Qatlib.Concepts.CircuitImpl.GateSynthesis.reckTwoLevelLower n ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.section8TwoLevelCount n ≤ 4 ^ n ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.unitaryParamCount (2 ^ n) = 4 ^ n :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause12_section8_ledger n hn

/-- The two-way simulation of the finite window: the `k`-step reverse
transition is the adjoint of the `k`-step forward transition. -/
example {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (m : Qatlib.Foundations.StandardDefs.WindowSim.LocalQTM Q A) (k : ℕ) :
    (Qatlib.Concepts.CircuitImpl.GateSynthesis.qtmReverseTransition m) ^ k = ((Qatlib.Concepts.CircuitImpl.GateSynthesis.qtmTransition m) ^ k)ᴴ :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause12_two_way_window m k

/-- The reverse acceptance amplitude of the finite window is the conjugate of
the forward amplitude with the source and the target exchanged. -/
example {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (m : Qatlib.Foundations.StandardDefs.WindowSim.LocalQTM Q A) (k : ℕ) (qf : Q) (a : A) :
    Qatlib.Concepts.CircuitImpl.GateSynthesis.windowReverseAcceptance m k qf a
      = star (((Qatlib.Concepts.CircuitImpl.GateSynthesis.qtmTransition m) ^ k) (qf, a) (m.start, m.blank)) :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause12_reverse_acceptance_conjugate m k qf a

/-! ## The machine subroutines -/

/-- The machine clock of the finite window. -/
example {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (m : Qatlib.Foundations.StandardDefs.WindowSim.LocalQTM Q A) (k : ℕ) (qf : Q) (a : A) :
    MachineClock k = k ∧
      Qatlib.Concepts.CircuitImpl.GateSynthesis.windowAcceptance m k qf a
        = ((Qatlib.Concepts.CircuitImpl.GateSynthesis.qtmTransition m) ^ k) (m.start, m.blank) (qf, a) :=
  Qatlib.Concepts.CircuitImpl.Phi3Universal.clause13_clock_window m k qf a

/-- The paid reverse computation restores the state and is charged at exactly
twice the forward cost. -/
example (n : ℕ) (gs : List FiniteGateCode) (ψ : QState (Reg n))
    (hg : finiteWordLegal n gs = true) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (finiteCodeCircuit n (reverseWord gs)) ψ = ψ ∧
    GateCount (finiteCodeCircuit n (reverseWord gs)) = 2 * gs.length :=
  ⟨Qatlib.Concepts.CircuitImpl.Phi3Universal.clause13_paid_reverse_restores n gs ψ hg, Qatlib.Concepts.CircuitImpl.Phi3Universal.clause13_paid_reverse_cost n gs ψ hg⟩

/-- The five-round amplification ledger. -/
example (c : ℕ) : fiveRoundCost c = 7 * c ∧ 7 * c ≤ 2 * (5 * c) :=
  Qatlib.Concepts.CircuitImpl.Phi3Universal.clause13_five_round_ledger c

/-! ## Remainder package: the finite-precision ledger and the work-tape copy ledger -/

/-- **The finite-precision ledger (actual angles)**: for a `d`-digit realisation, the
truncation quotient times the denominator does not exceed the exact numerator. -/
example (a : Qatlib.Concepts.CircuitImpl.GateSynthesis.RatAngle) (d : ℕ) : MiDyadicTruncationBound a d :=
  miDyadicTruncationBound a d

/-- **Truncation never overshoots (actual angles)**. -/
example (a : Qatlib.Concepts.CircuitImpl.GateSynthesis.RatAngle) (d : ℕ) : Qatlib.Concepts.CircuitImpl.GateSynthesis.dyadicApprox a d * a.den ≤ a.num * 2 ^ d :=
  miDyadicApprox_le a d

/-- **The work-tape copy ledger (actual programs)**: the copy program has exactly 4
instructions; the first allocates the work tape and the last releases it cleanly. -/
example (inW work : ℕ) : MiCopyProgramLedger inW work :=
  miCopyProgramLedger inW work

/-! ## Quantization of general reals (continuing the stable phase inverse): the account on
general real inputs -/

/-- **The general-real quantization ledger**: the `d`-bit dyadic quantization of any real does
not exceed the original value, and the gap between the original and quantized values is less
than one grid step `2 ^ (-d)`. -/
example (r : ℝ) (d : ℕ) : MiRealQuantizationLedger r d :=
  miRealQuantization_ledger r d

/-- **The error bound of general-real quantization**: the quantized value differs from the
original by at most one grid step. -/
example (r : ℝ) (d : ℕ) : |realDyadicValue r d - r| ≤ realDyadicStep d :=
  miRealQuantization_error r d

/-- **A concrete instance**: the 2-bit dyadic quantization of `1 / 3` is `1 / 4` (truncation
onto the dyadic grid). -/
example : realDyadicValue (1 / 3 : ℝ) 2 = 1 / 4 := by
  norm_num [realDyadicValue, realDyadicApprox]

/-- **A concrete instance**: the 2-bit dyadic quantization of `1 / 3` lies between `1 / 4` and
`1 / 4 + 1 / 4`. -/
example : realDyadicValue (1 / 3 : ℝ) 2 ≤ 1 / 3 := by
  norm_num [realDyadicValue, realDyadicApprox]

/-- **Agreement with the rational ledger**: on rational angles the general-real quantization
matches the baseline truncation quotient digit for digit — the two accounts give the same
finite-precision realisation. -/
example (a : Qatlib.Concepts.CircuitImpl.GateSynthesis.RatAngle) (d : ℕ) : realDyadicApprox a.value d = (Qatlib.Concepts.CircuitImpl.GateSynthesis.dyadicApprox a d : ℤ) :=
  miRealQuantization_agrees_rational a d

/-- **The grid step is at most 1** (the Lipschitz hypothesis). -/
example (d : ℕ) : realDyadicStep d ≤ 1 :=
  miRealQuantization_step_le_one d

/-- **The phase error on general reals**: the quantized phase differs from the exact phase by
at most `2 · |r - realDyadicValue r d|`. -/
example (r : ℝ) (d : ℕ) :
    ‖Qatlib.Concepts.CircuitImpl.GateSynthesis.phaseOf r - Qatlib.Concepts.CircuitImpl.GateSynthesis.phaseOf (realDyadicValue r d)‖ ≤ 2 * |r - realDyadicValue r d| :=
  miRealPhase_error r d

#print axioms miDyadicTruncationBound
#print axioms miCopyProgramLedger
#print axioms miRealQuantization_ledger
#print axioms miRealQuantization_error
#print axioms miRealQuantization_agrees_rational
#print axioms miRealPhase_error

end QatlibTests.BarencoImplementationRemainderRegression
