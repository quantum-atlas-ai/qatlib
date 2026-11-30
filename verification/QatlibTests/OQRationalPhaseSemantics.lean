/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSPHaah19.Theory.PhaseConvention
public import Qatlib.Papers.QSPHaah19.Preprocessing.WordStability
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.NativeStandardPhaseWord

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace QatlibTests.RationalPhaseSemantics
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays Qatlib.Concepts.MatrixAccess.MatrixBackend.PolynomialArrays.SourceInput Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Prep Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords
open Polynomial
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.QspSimulation.WordModel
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
open scoped Classical BigOperators
open Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data

/-- The complete convention, matrix-word stability or actual word-count contract remains available to downstream consumers. -/
theorem native_standard_quarter_response (base : ℂ) (zs : List ℂ) :
    responseP ((-Complex.I)*base) (zs.map (fun z => (-Complex.I)*z))=
      C ((-Complex.I)^(zs.length+1))*standardResponseP base zs ∧
    responseQ ((-Complex.I)*base) (zs.map (fun z => (-Complex.I)*z))=
      C ((-Complex.I)^zs.length)*standardResponseQ base zs :=
  Qatlib.Papers.QSPHaah19.Theory.native_standard_quarter_response base zs

/-- The complete convention, matrix-word stability or actual word-count contract remains available to downstream consumers. -/
theorem nativePacketFromStandard_matrix_real_imag (data : PhaseData) (x s : ℝ)
    (hs : s*s=1-x*x) :
    ((responseP (gaussianRatComplex (nativePacketFromStandard data).base)
      ((nativePacketFromStandard data).phases.map gaussianRatComplex)).eval (x : ℂ)).re=
    (standardMatrixWord (gaussianRatComplex data.base) x s
      (data.phases.map gaussianRatComplex) false false).im :=
  Qatlib.Papers.QSPHaah19.Theory.nativePacketFromStandard_matrix_real_imag data x s hs

/-- The complete convention, matrix-word stability or actual word-count contract remains available to downstream consumers. -/
theorem standardMatrixWord_error (base other : ℂ) (zs ws : List ℂ) (x s δ : ℝ)
    (hs : s*s=1-x*x) (hb : ‖base‖=1) (ho : ‖other‖=1)
    (hz : ∀ z∈zs,‖z‖=1) (hw : ∀ w∈ws,‖w‖=1)
    (hδ : 0≤δ) (hphases : List.Forall₂ (fun z w => ‖z-w‖≤δ) zs ws) :
    ‖standardMatrixWord base x s zs-standardMatrixWord other x s ws‖≤
      ‖base-other‖+(zs.length : ℝ)*δ :=
  Qatlib.Papers.QSPHaah19.Preprocessing.standardMatrixWord_error base other zs ws x s δ hs hb ho hz hw hδ hphases

/-- The complete convention, matrix-word stability or actual word-count contract remains available to downstream consumers. -/
theorem native_standard_phase_word_counts {H : Type} [Fintype H] [DecidableEq H]
    (P Q : Matrix H H ℂ) (data : PhaseData) :
    adjointQueryCount (nativeStandardPhaseWord P Q data)=data.phases.length ∧
      adjointGateCount (nativeStandardPhaseWord P Q data)=data.phases.length+1 :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.RationalQsp.Data.native_standard_phase_word_counts P Q data

end QatlibTests.RationalPhaseSemantics
