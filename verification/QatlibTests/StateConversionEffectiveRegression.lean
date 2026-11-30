/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.StateConvLee10.EffectiveCert.StateConversionCertified
public import QatlibTests.StateConversionEffectiveCoreRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open QatlibTests.StateConversionEffectiveCoreRegression.Tests.StateConversionEffectiveRegression
open QatlibTests.StateConversionEffectiveCoreRegression
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.BitWordCompiler.WordComposition
open Qatlib.Concepts.NumericalWord.MixedWordError
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.ConversionCore.WitnessCompile
open Qatlib.Concepts.ConversionCore.WitnessCompile.RationalRectFactorization
open Qatlib.Concepts.GramQueryCore.LowerBoundTools
open Qatlib.Papers.StateConvLee10.EffectiveCert

/-! Strict construction consumers of the certified state-conversion package.
This module preserves the regression consumers and their retained imports.

The certified-construction package adds
its own strict consumers below.  They are *strict* in the sense that every claim is
either an executable verdict of the shipped code (a `norm_num`/`decide` run on the
shipped definitions) or a theorem of the shipped module; no claim rests on an
existence argument that the construction was meant to replace. -/

set_option autoImplicit false

namespace Qatlib.StateConversionCertifiedNextTests

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal ComplexOrder

/-! ## The bounded rational scale search -/

/-- The three-label instance of the strict consumers: the entries `-1`, `0`, `1`. -/
def testInstance : Fin 3 → ℚ := fun r => (r.val : ℚ) - 1

/-- The computed rational maximum of the instance is the exact rational `1`. -/
example : maxAbsRat testInstance = 1 := by
  norm_num [maxAbsRat, Finset.fold, testInstance]

/-- The computed maximum is bounded by the true filtered γ₂ scale. -/
example : maxAbsRat testInstance ≤ diagonalScaleReal testInstance :=
  maxAbsRat_le_scale testInstance

/-- The bounded search is an actual computation: with the budget `3` it returns the
Newton iterate `41/40`, the first iterate whose square is within `1/2` of the
instance maximum `1`. -/
example : scaleSearch (maxAbsRat testInstance) (1 / 2) 3 = some (41 / 40) := by
  norm_num [scaleSearch, newtonScale, maxAbsRat, Finset.fold, testInstance]

/-- The Newton iteration stays above the wanted square root and contracts: the
error of the third iterate is at most the initial error divided by `4^3`. -/
example : ((newtonScale 1 3) ^ 2 - 1) * 4 ^ 3 ≤ (1 + 1) ^ 2 - 1 :=
  newtonScale_err_le (M := 1) (by norm_num) 3

/-- The searched scale is positive and certifies the generated factorization: the
executable rational feasibility test accepts the certificate. -/
example : RationalRectFactorization.rationalCertValid
    (diagonalRectFactorization testInstance (41 / 40)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r; fin_cases r <;>
      norm_num [RationalRectFactorization.massQRational, diagonalRectFactorization,
        testInstance]
  · intro s; fin_cases s <;>
      norm_num [RationalRectFactorization.massVRational, diagonalRectFactorization,
        testInstance]
  · intro r s; fin_cases r <;> fin_cases s <;>
      norm_num [RationalRectFactorization.rationalResidual, diagonalRectFactorization,
        diagonalRectInstance, testInstance]

/-- An insufficient scale is rejected by the same executable test: the budget
`1/2` does not dominate the entry `-1`, so the error certificate is refused. -/
example : ¬ RationalRectFactorization.rationalCertValid
    (diagonalRectFactorization testInstance (1 / 2)) := by
  intro h
  have h1 := h.1 (0 : Fin 3)
  norm_num [RationalRectFactorization.massQRational, diagonalRectFactorization,
    testInstance] at h1

/-- The certificate data of the diagonal subdomain carries the searched scale and
the verdict of the executable test. -/
example : ∃ (fuel : ℕ) (t : ℚ) (C : DiagonalScaleCertificate testInstance),
    scaleSearch (maxAbsRat testInstance) (1 / 2) fuel = some t ∧
    C.scale = t ∧ 0 < t ∧ (∀ r, |testInstance r| ≤ t ^ 2) :=
  clause90_search_certificate testInstance (1 / 2) (by norm_num)

/-- The contract answer produced by the bounded search applies to a
concrete three-label instance. -/
example : ∃ (t : ℚ)
      (F : RationalRectFactorization 1 1 (diagonalRectInstance testInstance).A
        (diagonalRectInstance testInstance).Z),
      0 < t ∧
      (∀ r, |(testInstance r : ℝ)| ≤ (t : ℝ) ^ 2) ∧
      ((t : ℝ) ^ 2 ≤ diagonalScaleReal testInstance + (1 / 4 : ℝ)) ∧
      F.certValid := by
  obtain ⟨δ, fuel, t, F, hδ0, hδε, hsearch, hpos, hbound, hnear, hcert, hlo, hhi⟩ :=
    clause90_search_complete testInstance (1 / 4 : ℝ) (by norm_num)
  exact ⟨t, F, hpos, hbound, hnear, hcert⟩

/-- The contract statement itself, at a concrete instance and tolerance. -/
example : ∃ (t : ℚ)
      (F : RationalRectFactorization 1 1 (diagonalRectInstance testInstance).A
        (diagonalRectInstance testInstance).Z),
      0 < t ∧
      (∀ r, |(testInstance r : ℝ)| ≤ (t : ℝ) ^ 2) ∧
      ((t : ℝ) ^ 2 ≤ diagonalScaleReal testInstance + (1 / 4 : ℝ)) ∧
      F.certValid ∧
      ENNReal.ofReal (diagonalScaleReal testInstance) ≤
        sourceRectValue (rectComplex (diagonalRectInstance testInstance).A)
          (rectComplexZ (diagonalRectInstance testInstance).Z) ∧
      sourceRectValue (rectComplex (diagonalRectInstance testInstance).A)
          (rectComplexZ (diagonalRectInstance testInstance).Z) ≤ ENNReal.ofReal ((t : ℝ) ^ 2) :=
  clause90_complete testInstance (1 / 4 : ℝ) (by norm_num)

/-! ## The source-frame adaptation of the synthesis engine -/

/-- A concrete rational problem of the strict consumers: one label, two
coordinates, one address and one alphabet symbol. -/
def testProblem : SourceRationalProblem where
  count := 1
  dimension := 2
  addresses := 1
  alphabet := 1
  input := fun _ _ => 0
  start := fun _ _ => (0, 0)
  target := fun _ _ => (0, 0)

/-- The source frame of the concrete problem is five wires wide. -/
example : nativeFrameWidth testProblem = 5 := by decide

/-- The emitted word of the engine is the word read in the source frame:
the engine uses no synthesis ancilla. -/
example : emittedWord 1 (.h ⟨0, by decide⟩) 0 = [(.h ⟨0, by decide⟩)] := rfl

/-- The source-frame program of the engine's own emission is legal: the
letter is a fixed gate and the oracle access occupies the address and value
wires. -/
example : sourceNativeLegal testProblem
    (sourceFrameSynthesisProgram testProblem 1 (.h ⟨0, by decide⟩) 0 (by decide)) := by
  apply sourceFrameSynthesisProgram_legal

/-- The program pays exactly one oracle access: the unknown input label. -/
example : sourceNativeCalls
    (sourceFrameSynthesisProgram testProblem 1 (.h ⟨0, by decide⟩) 0 (by decide)) = 1 := by
  apply sourceFrameSynthesisProgram_calls

/-- The gate ledger is the gate count of the emitted word. -/
example : sourceNativeGates
      (sourceFrameSynthesisProgram testProblem 1 (.h ⟨0, by decide⟩) 0 (by decide))
    = (emittedWord 1 (.h ⟨0, by decide⟩) 0).length := by
  apply sourceFrameSynthesisProgram_gates

/-- The known matrix of the program is the matrix of the emitted word: the
oracle label is unknown at compile time and does not enter it. -/
example : sourceNativeKnownMatrix
      (sourceFrameSynthesisProgram testProblem 1 (.h ⟨0, by decide⟩) 0 (by decide))
    = localProgramMatrix (liftWordTo (by decide)
      (emittedWord 1 (.h ⟨0, by decide⟩) 0)) := by
  apply sourceFrameSynthesisProgram_knownMatrix

/-- The program carries the *same* emitted word as the engine. -/
example : (sourceFrameSynthesisProgram testProblem 1 (.h ⟨0, by decide⟩) 0 (by decide)).steps.tail
    = [(SourceNativeStep.local (.h ⟨0, by decide⟩))] := by
  rfl

/-- The oracle label is the first step of the program and occupies the address
and value wires. -/
example : (sourceFrameSynthesisProgram testProblem 1 (.h ⟨0, by decide⟩) 0 (by decide)).steps.head?
    = some (SourceNativeStep.query (sourceAccessWires testProblem 5 (by decide)) false) := by
  rfl

/-- The padded-frame error of the engine is zero: the emitted word
reproduces the gate exactly on the padded clean frame. -/
example : localProgramMatrix (emittedWord 1 (.h ⟨0, by decide⟩) 0) * padClean 1 1
    - padClean 1 1 * localGateMatrix (.h ⟨0, by decide⟩) = 0 := by
  apply clause94_sourceFrame_padded_error
  simp [IsFixedPrimitive]

/-! ## The numerical-access path -/

/-- The rational coordinate pair is read as the complex number with the two
rational parts. -/
example : ratCoordComplex (3, -1) = (3 : ℂ) - Complex.I := by
  norm_num [ratCoordComplex]
  ring

/-- **The chosen pair is the certified pair.**  For every problem with certified
access, the rational pair that the access promise selects is within the promised
precision of the true coordinate. -/
example : ∀ (d : SourceRealProblem) (hacc : sourceRealAccess d) (x : Fin d.count)
    (h : Fin d.dimension) (target : Bool) (r : ℕ),
    ‖ratCoordComplex (realCoordinateApprox d hacc x h target r) -
        (if target then d.target x h else d.start x h)‖ ≤ (1 / 2 : ℝ) ^ r :=
  fun d hacc x h target r => realCoordinateApprox_error d hacc x h target r

/-- The rationalisation of a real problem uses certified pairs. -/
example : ∀ (d : SourceRealProblem) (hacc : sourceRealAccess d) (R : ℕ)
    (x : Fin d.count) (h : Fin d.dimension),
    ‖ratCoordComplex ((rationalizeReal d hacc R).start x h) - d.start x h‖ ≤ (1 / 2 : ℝ) ^ R :=
  fun d hacc R x h => rationalizeReal_start_error d hacc R x h

/-- The full complex Gram matrix of the selected coordinates is within the
promised precision of the full complex Gram matrix of the true coordinates. -/
example : ∀ (d : SourceRealProblem) (hacc : sourceRealAccess d) (R : ℕ)
    (x : Fin d.count) (y : Fin d.count),
    ‖selectedComplexGram d hacc R x y - trueComplexGram d x y‖
      ≤ (1 / 2 : ℝ) ^ R *
          ((∑ h : Fin d.dimension, ‖d.start y h‖) + (∑ h : Fin d.dimension, ‖d.start x h‖)) +
        (1 / 2 : ℝ) ^ R * (1 / 2 : ℝ) ^ R * d.dimension :=
  fun d hacc R x y => selectedComplexGram_error d hacc R x y

end Qatlib.StateConversionCertifiedNextTests
