/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSingValue19.Implementation.PositiveOperatorAccess

@[expose] public section

open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.QSingValue19.Implementation

/-!
# Strict regression for the positive-operator access construction

This file is a strict regression anchor: it directly consumes the theorems of
`Qatlib.Papers.QSingValue19.Implementation.PositiveOperatorAccess` and fixes the
following behavior:

* for an unknown positive semidefinite effect **carrying no purification/POVM
  certificate**, the access word is produced by two-level gate synthesis of the
  unitary derived from the effect's **own spectral decomposition**: the word is
  legal, queries no oracle, has a bounded gate count, and acts as the image of
  that unitary;
* the bit control of the measurement approximation (the `2^{-b}` operator-norm
  bound) and its bit cost (`b+1` bits per eigenvalue, `(b+1)·card` bits in
  total);
* the general PREPARE backend: a legal circuit, unitarity, finite-digit parameter
  reliability (`32n/2^k`), the exact target state, and the access/gate resources
  (0 queries, `n` two-level macro gates).

Import wiring by itself is not mathematical completion evidence; every item here
is an actual consumption of established theorems.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace Qatlib.Encoding.Regression

open _root_.Matrix SignalProcessing
open scoped Classical BigOperators ENNReal _root_.Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- Regression: the unitary of the access word is given by the effect's own
spectral decomposition (not a supplied-unitary macro). -/
example (n : ℕ) (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef) :
    E = (effectAccess n E hE).unitary
      * Matrix.diagonal (fun j => ((effectAccess n E hE).eigenvalues j : ℂ))
      * (effectAccess n E hE).unitaryᴴ :=
  effectAccess_spectral n E hE

/-- Regression: the spectrum of the access word is nonnegative. -/
example (n : ℕ) (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef) (j : Reg n) :
    0 ≤ (effectAccess n E hE).eigenvalues j :=
  effectAccess_eigenvalues_nonneg n E hE j

/-- Regression: the actual gate resources of the access word. -/
example (n : ℕ) (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef) :
    reflectionLegal (effectAccess n E hE).word ∧
    QueryCount (reflectionCompile (effectAccess n E hE).word) = 0 ∧
    GateCount (reflectionCompile (effectAccess n E hE).word)
      = (effectAccess n E hE).word.length ∧
    (effectAccess n E hE).word.length ≤ 128*(n+1)^2*4^n :=
  effectAccess_word_resources n E hE

/-- Regression: the actual action of the access word. -/
example (n : ℕ) (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef)
    (ψ : QState (Reg n)) :
    Run 1 (reflectionCompile (effectAccess n E hE).word) (knownFrameEmbed n ψ)
      = knownFrameEmbed n ((effectAccess n E hE).unitary *ᵥ ψ) :=
  effectAccess_word_action n E hE ψ

/-- Regression: the rounding error bound for a `b`-bit mantissa. -/
example (b : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |x - (spectrumMantissa b x : ℝ) / (2 : ℝ)^b| ≤ ((2 : ℝ)⁻¹) ^ b :=
  spectrumMantissa_error b x hx

/-- Regression: the bit control and bit cost of the measurement approximation. -/
example (n : ℕ) (E : Matrix (Reg n) (Reg n) ℂ) (hE : E.PosSemidef) (b : ℕ)
    (hlam1 : ∀ j, (effectAccess n E hE).eigenvalues j ≤ 1) :
    ∃ E' : Matrix (Reg n) (Reg n) ℂ,
      E' = (effectAccess n E hE).unitary
        * Matrix.diagonal (fun j =>
            (((spectrumMantissa b ((effectAccess n E hE).eigenvalues j) : ℝ)
              / (2 : ℝ)^b : ℝ) : ℂ))
        * (effectAccess n E hE).unitaryᴴ ∧
      ‖E - E'‖ ≤ ((2 : ℝ)⁻¹) ^ b ∧
      (∀ j, spectrumMantissa b ((effectAccess n E hE).eigenvalues j) ≤ 2^b) ∧
      effectSpectrumBits n b = (b+1) * Fintype.card (Reg n) :=
  effectAccess_bit_control_and_cost n E hE b hlam1

/-- Regression: the general PREPARE backend — a legal circuit, unitarity, and
finite-digit parameter reliability. -/
example (n : ℕ) (w : Option (Fin n) → ℚ) (k : ℕ) (hw : ∀ a, 0 ≤ w a) :
    WellFormedAdjointCircuit (rationalWeightWord w k) ∧
    prepareFiniteDigit w k ∈ Matrix.unitaryGroup (Option (Fin n)) ℂ ∧
    ‖prepareFiniteDigit w k - prepareIdeal w‖ ≤ 32*(n : ℝ)/2^k :=
  ⟨(prepareFiniteDigit_wellFormed_unitary w k hw).1,
    (prepareFiniteDigit_wellFormed_unitary w k hw).2,
    prepareFiniteDigit_error w k hw⟩

/-- Regression: the ideal PREPARE produces the target state exactly, and the
target state is normalized. -/
example (n : ℕ) (w : Option (Fin n) → ℚ) (hw : ∀ a, 0 ≤ w a)
    (hZ : 0 < rationalWeightMass w) :
    prepareIdeal w *ᵥ Ket none = prepareTarget w ∧
    Normalized (prepareTarget w) :=
  ⟨(prepareIdeal_exact w hw hZ).1, (prepareIdeal_exact w hw hZ).2.1⟩

/-- Regression: the access/gate resources of the PREPARE backend. -/
example (n : ℕ) (w : Option (Fin n) → ℚ) (k : ℕ) :
    adjointQueryCount (rationalWeightWord w k) = 0 ∧
    adjointGateCount (rationalWeightWord w k) = n :=
  prepareFiniteDigit_resources w k

end Qatlib.Encoding.Regression
