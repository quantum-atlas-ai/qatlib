/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmosOracle
public import Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleCore
public import Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmosRange
public import Qatlib.Papers.CrouzeixLS26.AccessLower.BlockOutputSupportLower
public import Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSamplingReadout
public import Qatlib.Papers.CrouzeixLS26.AccessLower.ConstructorReadout
public import Qatlib.Papers.CrouzeixLS26.AccessLower.BlockOutputReadout
public import Qatlib.Papers.CrouzeixLS26.AccessLower.RationalPhaseSupport
public import Qatlib.Papers.CrouzeixLS26.AccessLower.PointSupportBits
public import Qatlib.Papers.CrouzeixLS26.AccessLower.PointSupportPrecisionLower
public import Qatlib.Papers.CrouzeixLS26.AccessLower.SupportAnswerTransport
public import Qatlib.Papers.CrouzeixLS26.AccessLower.ExpectedSupportBudgetLower
public import Qatlib.Papers.CrouzeixLS26.AccessLower.BudgetSamplingReadout
public import Qatlib.Papers.CrouzeixLS26.AccessLower.FrozenOutputWordTransport
public import Qatlib.Papers.CrouzeixLS26.AccessLower.KnownFrameOutputTransport

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.OQAccessLower1
open Matrix Qatlib.Foundations.PureStateMath Qatlib.Concepts.AmplitudeCore.PreparedReadout Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MonteCarloMean.FinDistBounds Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Papers.CrouzeixLS26.AccessLower.Coordinate Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointAmplify Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Papers.CrouzeixLS26.AccessLower Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling Qatlib.Papers.CrouzeixLS26.AccessLower.ConstructorReadout Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.halmos_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_halmos_unitary (z : ℂ) (hz : Complex.normSq z≤1) : halmos z∈Matrix.unitaryGroup Bool ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.halmos_unitary z hz

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.dataOracle_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_dataOracle_unitary {N : ℕ} (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) :
    dataOracle w z∈Matrix.unitaryGroup (Bool × Fin N) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.dataOracle_unitary w z hz

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.oracleRaw_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_oracleRaw_unitary {N : ℕ} (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) :
    oracleRaw w z∈Matrix.unitaryGroup (Basis N) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.oracleRaw_unitary w z hz

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.oracleRaw_zero`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_oracleRaw_zero {N : ℕ} (w : Fin N) : oracleRaw w 0=baselineRaw N := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.oracleRaw_zero w

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.oracle_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_oracle_unitary {N : ℕ} (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) :
    oracle w z∈Matrix.unitaryGroup (Bool × System N) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.oracle_unitary w z hz

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.oracleRaw_unmarked_entry`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_oracleRaw_unmarked_entry {N : ℕ} (w : Fin N) (z : ℂ) (p q : Basis N)
    (h : address p≠some w ∨ address q≠some w) : oracleRaw w z p q=baselineRaw N p q := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.oracleRaw_unmarked_entry w z p q h

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.oracle_compress`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_oracle_compress {N : ℕ} (w : Fin N) (z : ℂ) :
    compress (encodingFiber false) (oracle w z) (encodingFiber false)=compressedTarget w z := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.oracle_compress w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.input_block_encoding`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_input_block_encoding {N : ℕ} (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) :
    BlockEncoding (target w z) (oracle w z) (encodingFiber false) (encodingFiber false) 2 0 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.input_block_encoding w z hz

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_nonnormal`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_target_nonnormal {N : ℕ} (w : Fin N) (z : ℂ) :
    target w z*(target w z).conjTranspose≠(target w z).conjTranspose*target w z := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_nonnormal w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_norm`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_target_norm {N : ℕ} (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) : ‖target w z‖=2 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_norm w z hz

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.baselineRaw_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_baselineRaw_unitary (N : ℕ) (hN : 0<N) : baselineRaw N∈Matrix.unitaryGroup (Basis N) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.baselineRaw_unitary N hN

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.directedRaw_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_directedRaw_unitary {N : ℕ} (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) (mode : Bool) :
    directedRaw w z mode∈Matrix.unitaryGroup (Basis N) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.directedRaw_unitary w z hz mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.directedBaseline_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_directedBaseline_unitary (N : ℕ) (hN : 0<N) (mode : Bool) :
    directedBaseline N mode∈Matrix.unitaryGroup (Basis N) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.directedBaseline_unitary N hN mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.directedRaw_unmarked_column`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_directedRaw_unmarked_column {N : ℕ} (w : Fin N) (z : ℂ) (mode : Bool) (p q : Basis N)
    (hq : address q≠some w) : directedRaw w z mode p q=directedBaseline N mode p q := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.directedRaw_unmarked_column w z mode p q hq

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.controlledRaw_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_controlledRaw_unitary {N : ℕ} (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) (mode : Bool) :
    controlledRaw w z mode∈Matrix.unitaryGroup (Basis N × Bool) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.controlledRaw_unitary w z hz mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.controlledBaseline_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_controlledBaseline_unitary (N : ℕ) (hN : 0<N) (mode : Bool) :
    controlledBaseline N mode∈Matrix.unitaryGroup (Basis N × Bool) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.controlledBaseline_unitary N hN mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.controlledRaw_unmarked_column`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_controlledRaw_unmarked_column {N : ℕ} (w : Fin N) (z : ℂ) (mode : Bool)
    (p q : Basis N × Bool) (hq : address q.1≠some w) :
    controlledRaw w z mode p q=controlledBaseline N mode p q := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.controlledRaw_unmarked_column w z mode p q hq

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.workspaceOracle_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_workspaceOracle_unitary {W : Type} [Fintype W] [DecidableEq W] {N : ℕ}
    (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) (mode : Bool) :
    workspaceOracle (W := W) w z mode∈Matrix.unitaryGroup ((Basis N × Bool) × W) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.workspaceOracle_unitary w z hz mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.workspaceBaseline_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_workspaceBaseline_unitary (W : Type) [Fintype W] [DecidableEq W] (N : ℕ) (hN : 0<N) (mode : Bool) :
    workspaceBaseline W N mode∈Matrix.unitaryGroup ((Basis N × Bool) × W) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.workspaceBaseline_unitary W N hN mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.workspaceOracle_unmarked_column`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_workspaceOracle_unmarked_column {W : Type} [Fintype W] [DecidableEq W] {N : ℕ}
    (w : Fin N) (z : ℂ) (mode : Bool) (p q : (Basis N × Bool) × W)
    (hq : address q.1.1≠some w) : workspaceOracle w z mode p q=workspaceBaseline W N mode p q := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.workspaceOracle_unmarked_column w z mode p q hq

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.controlledRaw_inverse_mode`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_controlledRaw_inverse_mode {N : ℕ} (w : Fin N) (z : ℂ) :
    controlledRaw w z false=(controlledRaw w z true).conjTranspose := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.controlledRaw_inverse_mode w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.workspaceOracle_inverse_mode`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_workspaceOracle_inverse_mode {W : Type} [Fintype W] [DecidableEq W] {N : ℕ}
    (w : Fin N) (z : ℂ) : workspaceOracle (W := W) w z false=(workspaceOracle (W := W) w z true).conjTranspose := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.workspaceOracle_inverse_mode w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.finiteOracle_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_finiteOracle_unitary (W : Type) [Fintype W] [DecidableEq W] {N : ℕ}
    (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) (mode : Bool) :
    finiteOracle W w z mode∈Matrix.unitaryGroup (Fin (queryDim W N)) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.finiteOracle_unitary W w z hz mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.finiteBaseline_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_finiteBaseline_unitary (W : Type) [Fintype W] [DecidableEq W] (N : ℕ) (hN : 0<N) (mode : Bool) :
    finiteBaseline W N mode∈Matrix.unitaryGroup (Fin (queryDim W N)) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.finiteBaseline_unitary W N hN mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.finiteOracle_unmarked_column`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_finiteOracle_unmarked_column (W : Type) [Fintype W] [DecidableEq W] {N : ℕ}
    (w : Fin N) (z : ℂ) (mode : Bool) (p q : Fin (queryDim W N))
    (hq : finiteAddress W N q≠some w) : finiteOracle W w z mode p q=finiteBaseline W N mode p q := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.finiteOracle_unmarked_column W w z mode p q hq

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.queryDim_formula`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_queryDim_formula (W : Type) [Fintype W] (N : ℕ) : queryDim W N=4*(N+2)*Fintype.card W := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.queryDim_formula W N

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.actual_joint_query_error`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_actual_joint_query_error {Θ W : Type} [Fintype Θ] [Fintype W] [DecidableEq W] {N : ℕ}
    (π : FinDist Θ) (hN : 0<N) (z : Θ → ℂ) (hz : ∀ θ,Complex.normSq (z θ)≤1)
    (mode : Bool) (ρ : Operator (queryDim W N)) (hρ : ρ.PosSemidef) :
    (∑ h : Θ × Fin N,(Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.jointMarkedPrior π N hN).prob h*
      (Matrix.traceNorm (finiteOracle W h.2 (z h.1) mode*ρ*(finiteOracle W h.2 (z h.1) mode).conjTranspose-
        finiteBaseline W N mode*ρ*(finiteBaseline W N mode).conjTranspose)/2))≤
      (2/Real.sqrt N)*(Matrix.trace ρ).re := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.actual_joint_query_error π hN z hz mode ρ hρ

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.rawFrame_isometry`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_rawFrame_isometry (N : ℕ) : IsIsometry (rawFrame N) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.rawFrame_isometry N

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.raw_compression`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_raw_compression {N : ℕ} (w : Fin N) (z : ℂ) :
    compress (rawFrame N) (oracleRaw w z) (rawFrame N)=compressedTarget w z := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.raw_compression w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.raw_input_block_encoding`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_raw_input_block_encoding {N : ℕ} (w : Fin N) (z : ℂ) (hz : Complex.normSq z≤1) :
    BlockEncoding (target w z) (oracleRaw w z) (rawFrame N) (rawFrame N) 2 0 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.raw_input_block_encoding w z hz

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.finiteOracle_inverse_mode`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_finiteOracle_inverse_mode (W : Type) [Fintype W] [DecidableEq W] {N : ℕ} (w : Fin N) (z : ℂ) :
    finiteOracle W w z false=(finiteOracle W w z true).conjTranspose := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.finiteOracle_inverse_mode W w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.actual_joint_support_bound`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_actual_joint_support_bound {Θ W : Type} [Fintype Θ] [DecidableEq Θ]
    [Fintype W] [DecidableEq W] {N R : ℕ} (π : FinDist Θ) (hN : 0<N)
    (z : Θ → ℂ) (hz : ∀ θ,Complex.normSq (z θ)≤1)
    (S : (Θ × Fin N) → ℝ → Fin R) (B : ℝ → Fin R)
    (P : Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.Program (queryDim W N) R)
    (ρ : Operator (queryDim W N)) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re=1)
    (bad : (Θ × Fin N) → ℝ → Prop) (hS : ∀ h a,¬bad h a → S h a=B a) (s : ℕ) (v : ℝ)
    (hv : ∀ a,(∑ h∈Finset.univ.filter (fun h => bad h a),(Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.jointMarkedPrior π N hN).prob h)≤v)
    (hc : ∀ p : Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.Path P, (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathCharge P p).2 ≤ s) :
    (∑ hp,|(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw (Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.jointMarkedPrior π N hN)
      (fun h => Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathLaw
        (fun mode => Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.oracleChannel (finiteOracle W h.2 (z h.1) mode)
          (finiteOracle_unitary W h.2 (z h.1) (hz h.1) mode)) (S h) P ρ hρ htrace)).prob hp-
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw (Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.jointMarkedPrior π N hN)
        (fun _ => Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathLaw
          (fun mode => Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.oracleChannel (finiteBaseline W N mode) (finiteBaseline_unitary W N hN mode))
          B P ρ hρ htrace)).prob hp|)/2≤
      4*(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.queryDepth P : ℝ)/Real.sqrt N+(s : ℝ)*v := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.actual_joint_support_bound π hN z hz S B P ρ hρ htrace bad hS s v hv hc

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.controlledRaw_forward_component`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_controlledRaw_forward_component {N : ℕ} (w : Fin N) (z : ℂ) (p q : Basis N) :
    controlledRaw w z true (p,true) (q,true)=oracleRaw w z p q := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.controlledRaw_forward_component w z p q

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.finiteOracle_apply_image`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosOracle_finiteOracle_apply_image (W : Type) [Fintype W] [DecidableEq W] {N : ℕ}
    (w : Fin N) (z : ℂ) (mode : Bool) (p q : QueryBasis W N) :
    finiteOracle W w z mode (finiteEquiv W N p) (finiteEquiv W N q)=workspaceOracle w z mode p q := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.finiteOracle_apply_image W w z mode p q

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.SharedOracleInputLower.oracle_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_SharedOracleInputLowerExperiment_oracle_unitary (c l : ℝ) (h : c^2+l^2=1) :
    oracle c l ∈ unitaryGroup (Bool × Bool) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower.oracle_unitary c l h

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.SharedOracleInputLower.oracle_compress`; all original parameters and hypotheses are retained. -/
theorem contract_SharedOracleInputLowerExperiment_oracle_compress (c l : ℝ) :
    compress (encodingFiber false) (oracle c l) (encodingFiber false) =
      (c : ℂ) • jordan := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower.oracle_compress c l

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.SharedOracleInputLower.jordan_norm`; all original parameters and hypotheses are retained. -/
theorem contract_SharedOracleInputLowerExperiment_jordan_norm : ‖jordan‖ = 1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower.jordan_norm

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.SharedOracleInputLower.jordan_nonnormal`; all original parameters and hypotheses are retained. -/
theorem contract_SharedOracleInputLowerExperiment_jordan_nonnormal : jordan * jordanᴴ ≠ jordanᴴ * jordan := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower.jordan_nonnormal

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_rayleigh`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_target_rayleigh {N : ℕ} (w : Fin N) (z : ℂ) (x : EuclideanSpace ℂ (System N)) :
    inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (target w z) x)=
      2*star (x (.inl false))*x (.inl true)+2*z*star (x (.inr w))*x (.inr w) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_rayleigh w z x

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_unit_mass`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_target_unit_mass {N : ℕ} (x : EuclideanSpace ℂ (System N)) (hx : ‖x‖=1) :
    ‖x (.inl false)‖^2+‖x (.inl true)‖^2+(∑ j : Fin N,‖x (.inr j)‖^2)=1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_unit_mass x hx

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_rayleigh_norm_bound`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_target_rayleigh_norm_bound {N : ℕ} (w : Fin N) (z : ℂ)
    (x : EuclideanSpace ℂ (System N)) (hx : ‖x‖=1) :
    ‖inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (target w z) x)‖ ≤ max 1 (2*‖z‖) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_rayleigh_norm_bound w z x hx

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.markVector_norm`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_markVector_norm {N : ℕ} (w : Fin N) : ‖markVector w‖=1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.markVector_norm w

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.markVector_rayleigh`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_markVector_rayleigh {N : ℕ} (w : Fin N) (z : ℂ) :
    inner ℂ (markVector w) (Matrix.toEuclideanCLM (𝕜 := ℂ) (target w z) (markVector w))=2*z := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.markVector_rayleigh w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.coreVector_norm`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_coreVector_norm {N : ℕ} (u : ℂ) (hu : ‖u‖=1) : ‖coreVector (N := N) u‖=1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.coreVector_norm u hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.coreVector_rayleigh`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_coreVector_rayleigh {N : ℕ} (w : Fin N) (z u : ℂ) :
    inner ℂ (coreVector u) (Matrix.toEuclideanCLM (𝕜 := ℂ) (target w z) (coreVector u))=u := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.coreVector_rayleigh w z u

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_mark_point`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_target_mark_point {N : ℕ} (w : Fin N) (z : ℂ) : 2*z∈Qatlib.Foundations.OpCalculus.ContourCalc.matrixNumericalRange (target w z) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_mark_point w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_unit_point`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_target_unit_point {N : ℕ} (w : Fin N) (z u : ℂ) (hu : ‖u‖=1) : u∈Qatlib.Foundations.OpCalculus.ContourCalc.matrixNumericalRange (target w z) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_unit_point w z u hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_actual_maximum`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_target_actual_maximum {N : ℕ} (w : Fin N) (z : ℂ) :
    IsGreatest ((fun a : ℂ => ‖a‖) '' Qatlib.Foundations.OpCalculus.ContourCalc.matrixNumericalRange (target w z)) (max 1 (2*‖z‖)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_actual_maximum w z

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_rayleigh_support_bound`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_target_rayleigh_support_bound {N : ℕ} (w : Fin N) (z u : ℂ) (hu : ‖u‖=1)
    (x : EuclideanSpace ℂ (System N)) (hx : ‖x‖=1) :
    (star u*inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) (target w z) x)).re ≤
      max 1 (star u*(2*z)).re := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_rayleigh_support_bound w z u hu x hx

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.target_actual_support`; all original parameters and hypotheses are retained. -/
theorem contract_MarkedHalmosRange_target_actual_support {N : ℕ} (w : Fin N) (z u : ℂ) (hu : ‖u‖=1) :
    IsGreatest ((fun a : ℂ => (star u*a).re) '' Qatlib.Foundations.OpCalculus.ContourCalc.matrixNumericalRange (target w z))
      (max 1 (star u*(2*z)).re) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.target_actual_support w z u hu

end QatlibTests.OQAccessLower1
