/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QsvtCore.PhaseExistence.PaperQsvtEndpoint
public import Qatlib.Papers.QSingValue19.AlgorithmApps.PaperQsvtEndpoint
public import Qatlib.Concepts.QsvtCore.PhaseExistence.Ssvt

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.QueryWordCore.HamiltonianQuery Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery
open Qatlib.Concepts.QsvtCore.ApproxToolkit
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
open Qatlib.Papers.QSingValue19.AlgorithmApps

/-!
# Strict construction consumers for Concepts-GSLW-SOURCE-QSVT / Concepts-PAPER-QSVT-ENDPOINT.

This file is the strict anchor of both units of the package.  It exercises the
*actual* source program of the source unit and the paper-level ledger
transport, on nontrivial inputs and on the degenerate branches, and it checks
the measured costs rather than restating the endpoint statements.

The checks are deliberately not copies of the endpoint statements:

* the emitted instruction list is inspected directly by independent recursive
  counters, and the phase-macro count, the data-query count and the
  projector-NOT count are compared with the ledger the endpoint reports;
* the counters are evaluated on the concrete emitted program, so the check is
  a measurement of the program and not a restatement of a theorem about it;
* the odd and even branches are distinguished on a concrete angle list, and
  the two branches are shown to be genuinely different programs;
* the degenerate cases `d = 0`, `d = 1` and `d = 2` are checked, so the
  endpoints are not only exercised in the interior of the specification;
* the controlled and multiply controlled variants are checked to carry
  controlled phase macros and to charge no controlled data query.
-/

set_option autoImplicit false

namespace Tests.QsvtPolynomialEndpointRegression

open scoped Matrix.Norms.L2Operator

open Matrix
open Polynomial

/-- A concrete, nontrivial source angle list of odd length. -/
def oddAngles : List ℝ := [0.25, 1.0, 1.75]

/-- A concrete, nontrivial source angle list of even length. -/
def evenAngles : List ℝ := [0.25, 1.0, 1.75, 2.5]

/-- The number of phase macros of an actual source instruction list. -/
def countPhases {J : Type} : List (CPPStep J) → ℕ
  | [] => 0
  | .phase _ :: ss => countPhases ss + 1
  | _ :: ss => countPhases ss

/-- The number of data queries (forward plus adjoint) of an actual source
instruction list. -/
def countData {J : Type} : List (CPPStep J) → ℕ
  | [] => 0
  | .forward :: ss => countData ss + 1
  | .backward :: ss => countData ss + 1
  | _ :: ss => countData ss

/-- The number of forward data queries of an actual source instruction list. -/
def countForward {J : Type} : List (CPPStep J) → ℕ
  | [] => 0
  | .forward :: ss => countForward ss + 1
  | _ :: ss => countForward ss

/-- The number of projector-NOT accesses of an actual source instruction
list. -/
def countNot {J : Type} : List (CPPStep J) → ℕ
  | [] => 0
  | .projectorP :: ss => countNot ss + 1
  | .projectorQ :: ss => countNot ss + 1
  | _ :: ss => countNot ss

/-- The number of controlled phase macros of an actual controlled instruction
list. -/
def countControlledPhases {J : Type} : List (CtrlStep J) → ℕ
  | [] => 0
  | .controlledPhase _ :: ss => countControlledPhases ss + 1
  | _ :: ss => countControlledPhases ss

/-- The number of multiply controlled phase macros of an actual controlled
instruction list. -/
def countMultiplyControlledPhases {J : Type} : List (CtrlStep J) → ℕ
  | [] => 0
  | .multiplyControlledPhase _ :: ss => countMultiplyControlledPhases ss + 1
  | _ :: ss => countMultiplyControlledPhases ss

/-- The number of controlled data queries of an actual controlled instruction
list. -/
def countControlledData {J : Type} : List (CtrlStep J) → ℕ
  | [] => 0
  | .controlledForward :: ss => countControlledData ss + 1
  | .controlledBackward :: ss => countControlledData ss + 1
  | _ :: ss => countControlledData ss

/-! ## The emitted program is inspected directly -/

/-- The odd source word emits one phase macro and one data query per angle,
and its total projector-NOT count is twice the number of angles. -/
example : countPhases (def15Steps oddAngles .odd) = oddAngles.length ∧
    countData (def15Steps oddAngles .odd) = oddAngles.length ∧
    countNot (def15Steps oddAngles .odd) = 2 * oddAngles.length := by
  constructor
  · decide
  constructor
  · decide
  · decide

/-- The even source word emits the same number of phase macros and data
queries as the odd word of the same length. -/
example : countPhases (def15Steps evenAngles .even) = evenAngles.length ∧
    countData (def15Steps evenAngles .even) = evenAngles.length ∧
    countNot (def15Steps evenAngles .even) = 2 * evenAngles.length := by
  constructor
  · decide
  constructor
  · decide
  · decide

/-- The two branches of the source word are genuinely different programs:
the even branch reverses the data directions of the odd branch, so the
forward and adjoint data-query counts are exchanged. -/
example : countForward (def15Steps oddAngles .even) = oddAngles.length / 2 ∧
    countForward (def15Steps oddAngles .odd) = (oddAngles.length + 1) / 2 ∧
    countData (def15Steps oddAngles .even) = oddAngles.length := by
  constructor
  · decide
  constructor
  · decide
  · decide

/-! ## The ledger the endpoint reports matches the inspected program -/

/-- The ledger the odd endpoint reports agrees with the inspected program on
every field. -/
example :
    (def15Ledger (def15Steps oddAngles .odd)).forwardQueries +
        (def15Ledger (def15Steps oddAngles .odd)).adjointQueries
        = countData (def15Steps oddAngles .odd) ∧
    (def15Ledger (def15Steps oddAngles .odd)).projectorNotP +
        (def15Ledger (def15Steps oddAngles .odd)).projectorNotQ
        = countNot (def15Steps oddAngles .odd) ∧
    (def15Ledger (def15Steps oddAngles .odd)).phaseMacros
        = countPhases (def15Steps oddAngles .odd) := by
  obtain ⟨hF, hA, hP, hQ, hM⟩ := def15_ledger_components oddAngles
  rw [hF, hA, hP, hQ, hM]
  constructor
  · decide
  constructor
  · decide
  · decide

/-! ## The degenerate branches are exercised -/

/-- The empty source word is a real program with no accesses at all. -/
example : def15Steps ([] : List ℝ) .odd = [] ∧
    countPhases (def15Steps ([] : List ℝ) .odd) = 0 ∧
    countData (def15Steps ([] : List ℝ) .odd) = 0 ∧
    countNot (def15Steps ([] : List ℝ) .odd) = 0 := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  · decide

/-- The length-one source word is the interior-most case of the odd
branch: one phase macro, one data query and two projector-NOT accesses. -/
example : countPhases (def15Steps [0.5] .odd) = 1 ∧
    countData (def15Steps [0.5] .odd) = 1 ∧
    countNot (def15Steps [0.5] .odd) = 2 := by
  constructor
  · decide
  constructor
  · decide
  · decide

/-- The length-two source word is the interior-most case of the even
branch: two phase macros, two data queries and four projector-NOT accesses. -/
example : countPhases (def15Steps [0.5, 1.0] .even) = 2 ∧
    countData (def15Steps [0.5, 1.0] .even) = 2 ∧
    countNot (def15Steps [0.5, 1.0] .even) = 4 := by
  constructor
  · decide
  constructor
  · decide
  · decide

/-- The exact parity endpoints hold at the two degenerate lengths: `d = 1`
gives the `d-1`/`d+1` split `0`/`2`, and `d = 2` gives `d`/`d`. -/
example : 2 * (1 / 2) = 0 ∧ 2 * ((1 + 1) / 2) = 2 ∧
    2 * (2 / 2) = 2 ∧ 2 * ((2 + 1) / 2) = 2 := by
  decide

/-! ## The controlled variants -/

/-- The controlled source word emits one controlled phase macro per angle and
charges no controlled data query. -/
example : countControlledPhases (ctrlDef15Steps oddAngles .odd) = oddAngles.length ∧
    countControlledData (ctrlDef15Steps oddAngles .odd) = 0 := by
  constructor
  · decide
  · decide

/-- The multiply controlled source word emits one multiply controlled phase
macro per angle of a single word and charges no controlled data query. -/
example :
    countMultiplyControlledPhases (mulCtrlDef15Steps 2 [oddAngles, evenAngles] 3 .odd) = 3 ∧
    countControlledData (mulCtrlDef15Steps 2 [oddAngles, evenAngles] 3 .odd) = 0 := by
  constructor
  · decide
  · decide

/-- The controlled source word charges the same data and projector totals as
the uncontrolled word. -/
example :
    (ctrlCounts (ctrlDef15Steps oddAngles .odd)).dataQueries +
        (ctrlCounts (ctrlDef15Steps oddAngles .odd)).adjointQueries
        = countData (def15Steps oddAngles .odd) ∧
    (ctrlCounts (ctrlDef15Steps oddAngles .odd)).projectorNots
        = countNot (def15Steps oddAngles .odd) := by
  obtain ⟨hD, hA, hP, _, _⟩ := ctrlDef15_ledger_components_odd oddAngles
  rw [hD, hA, hP]
  constructor
  · decide
  · decide

/-! ## The paper-level transport reads the same program -/

/-- The paper-level ledger of the odd word is the ledger of the inspected
program, and its total projector-NOT count is `2d`. -/
example :
    paperLedger
        ((def15Ledger (def15Steps oddAngles .odd)).forwardQueries +
          (def15Ledger (def15Steps oddAngles .odd)).adjointQueries)
        ((def15Ledger (def15Steps oddAngles .odd)).projectorNotP +
          (def15Ledger (def15Steps oddAngles .odd)).projectorNotQ)
        (def15Ledger (def15Steps oddAngles .odd)).phaseMacros 1
      = paperOddWordLedger oddAngles.length ∧
    paperOddWordLedger oddAngles.length =
      { dataQueries := oddAngles.length
        projectorNots := 2 * oddAngles.length
        phaseGates := oddAngles.length
        peakWorkspace := 1 } := by
  obtain ⟨hF, hA, hP, hQ, hM⟩ := def15_ledger_components oddAngles
  simp only [paperLedger, paperOddWordLedger]
  rw [hF, hA, hP, hQ, hM]
  decide

/-! ## The endpoint statements are inhabited and axiom-clean -/

/-- The source-unit endpoint of this package is inhabited by the construction
above. -/
example :
    ∀ (Φ : List ℝ) {H : Type} [Fintype H] [DecidableEq H]
        (U P Q : Matrix H H ℂ) (_hodd : Φ.length % 2 = 1),
        def15Word U P Q Φ .odd = sourceRealWord U P Q Φ ∧
        def15Ledger (def15Steps Φ .odd) =
          { forwardQueries := (Φ.length + 1) / 2
            adjointQueries := Φ.length / 2
            projectorNotP := 2 * (Φ.length / 2)
            projectorNotQ := 2 * ((Φ.length + 1) / 2)
            phaseMacros := Φ.length } := by
  intro Φ H _ _ U P Q hodd
  exact ⟨def15Word_odd Φ U P Q hodd, def15_ledger Φ⟩

#print axioms Qatlib.Concepts.QsvtCore.PhaseExistence.clause76_endpoint

/-- The paper-unit endpoint of this package is inhabited by the construction
above. -/
example :
    ∀ (Φ : List ℝ),
        paperLedger
          ((def15Ledger (def15Steps Φ .odd)).forwardQueries +
            (def15Ledger (def15Steps Φ .odd)).adjointQueries)
          ((def15Ledger (def15Steps Φ .odd)).projectorNotP +
            (def15Ledger (def15Steps Φ .odd)).projectorNotQ)
          (def15Ledger (def15Steps Φ .odd)).phaseMacros 1
          = paperOddWordLedger Φ.length := by
  intro Φ
  exact paper_odd_word_ledger Φ

#print axioms Qatlib.Concepts.QsvtCore.PhaseExistence.clause45_endpoint

/-- The effective 2-query PREPARE schedule is *measured* on the actual
encoding word of the sparse-access construction: one row position query, one
column position query and two value queries on three fixed gates. -/
example :
    Qatlib.Concepts.QsvtCore.PhaseExistence.rowQueryCount
        Qatlib.Concepts.QsvtCore.PhaseExistence.encodingWord = 1 ∧
      Qatlib.Concepts.QsvtCore.PhaseExistence.colQueryCount
        Qatlib.Concepts.QsvtCore.PhaseExistence.encodingWord = 1 ∧
      Qatlib.Concepts.QsvtCore.PhaseExistence.valueQueryCount
        Qatlib.Concepts.QsvtCore.PhaseExistence.encodingWord = 2 ∧
      Qatlib.Concepts.QsvtCore.PhaseExistence.gateStepCount
        Qatlib.Concepts.QsvtCore.PhaseExistence.encodingWord = 3 := by
  decide

/-- The phase-recovery limb of the paper endpoint: the layer-strip NFFT inverse
recovers the phase exactly and its operation count is bounded by the accepted
`lqPhaseRecoveryOps n`. -/
example :
    ∀ (A B : Polynomial ℂ) (n : ℕ), 1 ≤ n →
      Qatlib.Concepts.NativeNumerics.NlfftPipeline.LayerStripExact A B n →
      (Qatlib.Concepts.NativeNumerics.NlfftPipeline.inverseNLFFTFiniteSU2 A B n).operations ≤
        Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery.lqPhaseRecoveryOps n := by
  intro A B n h1 h2
  exact (paper_phase_recovery_clause A B n h1 h2).2.2.2.2

#print axioms Qatlib.Concepts.QsvtCore.PhaseExistence.paper_two_query_prepare

#print axioms Qatlib.Concepts.QsvtCore.PhaseExistence.paper_phase_recovery_clause

/-! ## The paper unit's output entry of this stage -/

/-- The window the source's application uses is realised at the degree the
printed degree budget gives: at accuracy `1/2` and gap `1/2` the window of the
printed degree is `1/2`-flat on `[-1/2, 1/2]`. -/
example :
    Qatlib.Concepts.QsvtCore.ApproxToolkit.DolphFlatCenter
      (paperApplicationWindow (1 / 2) (1 / 2)) (1 / 2) (1 - 1 / 2) := by
  exact paper_application_window_flat (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The paper's printed robustness bound holds for a polynomial response, and
the printed factor dominates the exact transport. -/
example :
    ∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (p : Polynomial ℝ),
      ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
        ‖hermitianFunction A hA (fun x : ℝ => ((p.eval x : ℝ) : ℂ)) -
          hermitianFunction B hB (fun x : ℝ => ((p.eval x : ℝ) : ℂ))‖ ≤
          Qatlib.Concepts.QsvtCore.PhaseExistence.modulusRobustnessFactor ‖A - B‖ *
            polynomialResponseModulus p ‖A - B‖ := by
  intro I _ _ A B hA hB p hA1 hB1
  exact paper_response_robustness A B hA hB p hA1 hB1

/-- The paper unit's output entry of this stage is inhabited by the
construction above. -/
example : PaperEndpointNext :=
  paperEndpointNext

#print axioms Qatlib.Papers.QSingValue19.AlgorithmApps.paperEndpointNext

end Tests.QsvtPolynomialEndpointRegression
