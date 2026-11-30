/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.QPowerSimon97.StandardModel.SimonMachine
public import Qatlib.Papers.QPowerSimon97.StandardModel.SimonRetry
public import QatlibTests.SimonMachineCompletionCoreRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Papers.QPowerSimon97.StandardDefs
open QatlibTests.SimonMachineCompletionCoreRegression.Tests.SimonNativeRetryConstruction
open QatlibTests.SimonMachineCompletionCoreRegression
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AbelianDecoders.SimonDecoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QPowerSimon97.Recovery
open Qatlib.Concepts.PauliClifford.ExactRank

/-! Strict consumers of the Simon machine construction.
This module preserves the regression consumers and their retained imports. -/

/-! # Strict consumers of the standard-model bridge

The consumers below run the *actual* constructions of this package on
concrete data: a concrete classical binary oracle machine whose own spend is
computed, the instrumented equality comparison on a nontrivial and on a
degenerate register, the per-attempt classical cost of a concrete record,
the peak classical space of the sequential amplified decision in its
degenerate and its nontrivial case, and the standard machine cost of the
amplified decision.  Every check is on the real objects, not on a
restatement of the model. -/

set_option autoImplicit false

noncomputable section

namespace Tests.SimonMachineCompletionRegression

open scoped BigOperators ENNReal

/-! ## The concrete classical binary oracle machine -/

/-- A concrete classical binary oracle machine for the one-bit zero oracle:
it writes the zero answer into the answer register and reports that it has
finished after one elementary bit step. -/
def zeroOracleMachine : SimonOracleMachine 1 1 where
  init := fun x => (x, 0, false)
  step := fun c => if c.2.2 then c else (c.1, 0, true)

/-- The machine really realizes the one-bit zero oracle inside a one-bit-step
budget, and the budget is tight: the machine needs that step. -/
example : SimonOracleRealizes (fun _ : BooleanVec 1 => 0) zeroOracleMachine 1 := by
  intro x
  have hsp : simonOracleSpend zeroOracleMachine x 1 = 1 := by
    unfold simonOracleSpend
    rfl
  refine ⟨?_, ?_, ?_⟩
  · show simonOracleHaltedB zeroOracleMachine x 1 = true
    rfl
  · show simonOracleOutput zeroOracleMachine x 1 = 0
    rfl
  · rw [hsp]

/-- The machine's own spend on a query is one elementary bit step, and it is
the first step at which the machine has finished. -/
example : ∀ x : BooleanVec 1,
    simonOracleSpend zeroOracleMachine x 1 = 1 ∧
    simonOracleHaltedB zeroOracleMachine x 0 = false := by
  intro x
  constructor <;> rfl

/-- The spend is the first finishing time inside the budget: nothing earlier
in the budget has finished. -/
example : ∀ (x : BooleanVec 1) (j : ℕ),
    j < simonOracleSpend zeroOracleMachine x 1 → j ≤ 1 →
      simonOracleHaltedB zeroOracleMachine x j = false := by
  intro x j hj hj'
  exact simonOracleSpend_first zeroOracleMachine x 1 (by rfl) j hj hj'

/-! ## The instrumented equality comparison -/

/-- On a nontrivial register the comparison performs exactly one comparison
per bit and decides the fixed bitwise equality. -/
example (a b : Reg 3) :
    simonCompareCounted a b = (simonCompare a b, 3) := by
  exact simonCompareCounted_spec a b

/-- The degenerate zero-width register is decided without any comparison. -/
example (a b : Reg 0) : simonCompareCounted a b = (true, 0) := by
  exact simonCompareCounted_spec a b

/-- The comparison really distinguishes equal and unequal registers. -/
example : simonCompare (fun _ : Fin 2 => true) (fun _ : Fin 2 => true) = true ∧
    simonCompare (fun _ : Fin 2 => true) (fun _ : Fin 2 => false) = false := by
  decide

/-! ## The per-attempt classical cost -/

/-- The per-attempt cost of a concrete record is bounded by the standard
model's per-attempt expression, with the machine's own spend charged. -/
example : ∀ (f : BooleanVec 1 → BooleanVec 1)
    (_h : SimonOracleRealizes f zeroOracleMachine 1)
    (xs : SimonRetryRecord 1),
    simonAttemptBitCost zeroOracleMachine 1 xs
      ≤ 2 * 1 + 1 + (1 + 1) * 1 + simonBlockOpsBound 1 := by
  intro f _h xs
  exact simonAttemptBitCost_le _h xs

/-- The whole path of records is bounded by the number of attempts times the
per-attempt cost. -/
example : ∀ (f : BooleanVec 1 → BooleanVec 1)
    (_h : SimonOracleRealizes f zeroOracleMachine 1)
    (xs : List (SimonRetryRecord 1)),
    (xs.map (simonAttemptBitCost zeroOracleMachine 1)).sum
      ≤ xs.length * (2 * 1 + 1 + (1 + 1) * 1 + simonBlockOpsBound 1) := by
  intro f _h xs
  exact simonHistoryBitCost_le _h xs

/-- The unified clock of a path is bounded by the number of attempts times
the unified per-attempt cost. -/
example : ∀ (f : BooleanVec 1 → BooleanVec 1)
    (_h : SimonOracleRealizes f zeroOracleMachine 1)
    (xs : List (SimonRetryRecord 1)),
    (xs.map (simonAttemptUnifiedCost zeroOracleMachine 1)).sum
      ≤ xs.length * (simonAttemptQuantumSteps (n := 1).1 + simonAttemptQuantumSteps (n := 1).2.1
        + 2 * 1 + 1 + (1 + 1) * 1 + simonBlockOpsBound 1) := by
  intro f _h xs
  exact simonHistoryUnifiedCost_le _h xs

/-! ## The peak classical space of the sequential amplified decision -/

/-- The degenerate case of no runs at all retains no record. -/
example : ∀ f : BooleanVec 1 → BooleanVec 1,
    (simonSequentialAmplified f 1 0).2 = 0 := by
  intro f
  exact simon_sequential_peak_space f 1 0

/-- One run still retains at most one record. -/
example : ∀ f : BooleanVec 1 → BooleanVec 1,
    (simonSequentialAmplified f 1 1).2 = 1 := by
  intro f
  exact simon_sequential_peak_space f 1 1

/-- Many runs do not increase the peak: the space does not grow with the
number of repetitions. -/
example : ∀ (f : BooleanVec 1 → BooleanVec 1) (r : ℕ),
    (simonSequentialAmplified f 1 r).2 = if r = 0 then 0 else 1 := by
  intro f r
  exact simon_sequential_peak_space f 1 r

/-! ## The standard machine cost of the amplified decision -/

/-- The classical bit-time of the actual runs of the amplified decision is
bounded by the total of the per-run bounds. -/
example : ∀ (f : BooleanVec 1 → BooleanVec 1)
    (_h : SimonOracleRealizes f zeroOracleMachine 1)
    (rs : Fin 2 → (Fin 3 → AddChar (BooleanVec 1) ℂ)),
    simonAmplifiedBitCost zeroOracleMachine 1 rs
      ≤ 2 * (3 * 1 + simonEliminationBound 1 3 + 2 * 1 + 1) := by
  intro f _h rs
  exact simon_amplified_bit_cost_le 2 2 zeroOracleMachine 1 f _h rs

/-! ## The endpoint axiom audits -/

-- The `clause4_endpoint` is the standard-model bridge, and the
-- `clause5_endpoint` is the amplification, the total resources, the standard
-- machine cost bound and the peak space.  Their axiom closures are the
-- accepted ones.
#print axioms clause4_endpoint
#print axioms clause5_endpoint

/-! ## The local finite gate ledger of the native retry construction

The consumers below run the *actual* local gate words of the Simon
experiment: the word is a real list of local gates, its length is the exact
number of gates, the two Hadamard layers are the actual Hadamard transform of
the register, the record conversion is priced exactly, and the `G(n)` ledger
of the whole amplified decision is an equality on all four components. -/

namespace New

open scoped BigOperators ENNReal

/-- The local gate word of one sampling block on three wires has exactly six
gates, and they are the two Hadamard layers. -/
example : (simonLocalExperiment 3).length = 6 := by
  exact simonLocalExperiment_length 3

/-- The local gate word of two fresh samples on three wires has exactly
twelve gates. -/
example : (simonLocalBlock 3 2).length = 12 := by
  exact simonLocalBlock_length 3 2

/-- The local gate word of the whole amplified decision at the paper's
schedule has exactly `2 n (n + k) r` gates. -/
example : (simonLocalDecision 3 5 2).length = 2 * 3 * 5 * 2 := by
  exact simonLocalDecision_length 3 5 2

/-- The two Hadamard layers of the block are the actual Hadamard transform
of the register, applied twice. -/
example : Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.localProgramMatrix (simonLocalExperiment 2) = HadamardN 2 * HadamardN 2 := by
  exact simonLocalExperiment_matrix 2

/-- The record conversion of three fresh samples of two bits costs exactly
six classical bit steps. -/
example : simonRecordConversionCost (fun _ : Fin 3 => (fun _ : Fin 2 => false)) = 3 * 2 := by
  exact simonRecordConversionCost_eq (fun _ : Fin 3 => (fun _ : Fin 2 => false))

/-- The `G(n)` ledger of the amplified decision is an equality on all four
components. -/
example : (simonExactLedger 3 2 4).localGates = 2 * 3 * 5 * 4 ∧
    (simonExactLedger 3 2 4).oracleQueries = 20 ∧
    (simonExactLedger 3 2 4).measurements = 20 ∧
    (simonExactLedger 3 2 4).recordConversion = 60 := by
  exact simonExactLedger_eq 3 2 4

/-- The two-sided error of the amplified decision is the pair of the
fixed false-reject and false-accept masses. -/
example : (simonAmplifiedError 3 2 4).falseReject = ENNReal.ofReal ((4 : ℝ) * (1 / 2 : ℝ) ^ 2) ∧
    (simonAmplifiedError 3 2 4).falseAccept = ENNReal.ofReal ((3 / 4 : ℝ) ^ 4) := by
  simp [simonAmplifiedError]

/-- The false-accept mass of the paper's schedule stays above the rate-one
mass: the paper's schedule is exponentially small but not negligible on that
side. -/
example : (1 / 2 : ℝ)^7 < simonPaperFalseAccept 7 := by
  exact simonPaperFalseAccept_gt 7 (by omega)

/-- The false-reject mass of the paper's schedule is at most the rate-one
mass. -/
example : simonPaperFalseReject 7 ≤ (1 / 2 : ℝ)^7 := by
  exact simonPaperFalseReject_le 7 (by omega)

/-- The completing schedule is negligible on the false-accept side at every
integer rate. -/
example : simonNegligible simonCompletingFalseAccept := by
  exact simonCompletingFalseAccept_negligible

/-- The completing schedule is negligible on the false-reject side at every
integer rate. -/
example : simonNegligible simonCompletingFalseReject := by
  exact simonCompletingFalseReject_negligible

/-- The separation of Theorem 3.3/3.4 holds at the paper's schedule for a
multiple of four `n ≥ 64`, and the quantum budget fits inside the classical
birthday budget there. -/
example : Clause19Separation 64 (2 ^ (64 / 4)) (2 * 64) 64 := by
  exact (clause19_separation_at_schedule 64 (by omega) (by decide)).1

/-- The quantum budget `3 n²` fits inside the classical birthday budget
`2^(n/4)` from `n = 64` on. -/
example : 64 * (64 + 2 * 64) ≤ 2 ^ (64 / 4) := by
  exact (clause19_separation_at_schedule 64 (by omega) (by decide)).2.1

/-- The birthday term of the classical bound is at most `1/8` there. -/
example : ((2 ^ (64 / 4) * 2 ^ (64 / 4) : ℕ) : ENNReal) * (2 ^ 64 : ENNReal)⁻¹
    ≤ ENNReal.ofReal (1 / 8) := by
  exact ((clause19_separation_at_schedule 64 (by omega) (by decide)).1.2.2.2.2.2
    (by norm_num) (by norm_num)).1

/-! The endpoints of the native retry construction are the local gate bridge
and the two-sided separation, and their axiom closures are the accepted ones. -/
#print axioms clause18_endpoint
#print axioms clause19_endpoint

end New

end Tests.SimonMachineCompletionRegression
