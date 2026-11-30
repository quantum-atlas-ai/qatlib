/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSPHaah19.Preprocessing.GeneratedPacket

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace QatlibTests.RationalGeneratedPacket
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.SourceInput Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Prep Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords
open Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data
open Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data.SourceInput
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.IsPhase
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The paper consumer retains the complete source type, including all original zero/constant/nonconstant and PUE cases. -/
theorem source_original_generated_packet (cs : List ℚ) (N : ℕ) (E : ℚ) (hE : 0 < E)
    (htail : ∀ k,N+1 ≤ k → cs.getD k 0=0)
    (hparity : ∀ j : Fin (N+1),j.val%2≠N%2 → cs.getD j.val 0=0)
    (hnorm : ∀ x∈Set.Icc (-1 : ℝ) 1,|(nativeChebyshevPolynomialFrom 0 cs).eval x| ≤ 1) :
    ∃ (standard native : PhaseData) (trace : List ℕ),
      rootProjectionGeneratedPacket cs N E hparity=some (standard,native,trace) ∧
      native=nativePacketFromStandard standard ∧
      standard.phases.length=N ∧ ‖gaussianRatComplex standard.base‖=1 ∧
      (∀ z∈standard.phases,‖gaussianRatComplex z‖=1) ∧
      native.phases.length=N ∧ ‖gaussianRatComplex native.base‖=1 ∧
      (∀ z∈native.phases,‖gaussianRatComplex z‖=1) ∧
      (∀ x∈Set.Icc (-1 : ℝ) 1,
        |((responseP (gaussianRatComplex native.base) (native.phases.map gaussianRatComplex)).eval (x : ℂ)).re-
          (nativeChebyshevPolynomialFrom 0 cs).eval x| ≤ 13*(Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data.SourceInput.sourceInputU cs N E : ℝ)/32) ∧
      (nativeChebyshevMass (Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data.SourceInput.sourceResidual cs standard) : ℝ) ≤ 13*(E : ℝ)/32 ∧
      nativeChebyshevPacketCheck cs (Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data.SourceInput.sourceResidual cs standard) standard E=true :=
  Qatlib.Papers.QSPHaah19.Preprocessing.rational_chebyshev_packet cs N E hE htail hparity hnorm

end QatlibTests.RationalGeneratedPacket
