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
namespace QatlibTests.OQAccessLower3
open Matrix Qatlib.Foundations.PureStateMath Qatlib.Concepts.AmplitudeCore.PreparedReadout Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MonteCarloMean.FinDistBounds Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Papers.CrouzeixLS26.AccessLower.Coordinate Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointAmplify Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Papers.CrouzeixLS26.AccessLower Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling Qatlib.Papers.CrouzeixLS26.AccessLower.ConstructorReadout Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator

private def phaseDen (t : ℝ) : ℂ := 1-Complex.I*(t : ℂ)

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.scalar_probability_error`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_scalar_probability_error (z : ℂ) (a e : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (he1 : e≤1) (he : ‖z-(a : ℂ)‖≤e) : |‖z‖^2-a^2|≤3*e := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.scalar_probability_error z a e ha ha1 he1 he

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.block_entry_probability`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_block_entry_probability {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (T : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ)
    (i j : I) (a e : ℝ) (hb : BlockEncoding T U F F 1 e)
    (hentry : T i j=(a : ℂ)) (ha : 0≤a) (ha1 : a≤1) (he1 : e≤1) :
    |‖compress F U F i j‖^2-a^2|≤3*e := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.block_entry_probability T U F i j a e hb hentry ha ha1 he1

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.target_probability_gap`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_target_probability_gap (t : ℝ) (ht : 0<t) (ht1 : t≤1/4) :
    t≤baseProbability-hiddenProbability t := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.target_probability_gap t ht ht1

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.prepared_singleton_probability`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_prepared_singleton_probability {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (j i : H) :
    MeasureProb (preparedAAState U j) {i}=‖U i j‖^2 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.prepared_singleton_probability U j i

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.ae_error_envelope`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_ae_error_envelope (a t : ℝ) (M : ℕ) (hM : 2≤M)
    (ha : 0≤a) (ha1 : a≤1) (ht : 0<t) (ht1 : t≤1) (hbudget : 1024/t≤(M : ℝ)) :
    2*Real.pi*Real.sqrt (a*(1-a))/(M : ℝ)+Real.pi^2/(M : ℝ)^2≤t/100 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.ae_error_envelope a t M hM ha ha1 ht ht1 hbudget

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.block_entry_ae_readout`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_block_entry_ae_readout {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (T : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ)
    (k0 : K) (i j : I) (a t : ℝ) (M : ℕ) (hM : 2≤M)
    (hb : BlockEncoding T U (encodingFiber k0) (encodingFiber k0) 1 (t/100))
    (hentry : T i j=(a : ℂ)) (ha : 0≤a) (ha1 : a≤1)
    (ht : 0<t) (ht1 : t≤1/4) (hbudget : 1024/t≤(M : ℝ)) :
    let L := aeLaw M U (k0,j) {(k0,i)} hb.unitary hM
    (∑ z ∈ Finset.univ.filter (fun z : Fin M => |aeEstimate M z-a^2|≤t/25),L.prob z)≥8/Real.pi^2 ∧
      aeForwardAccesses (aeAccessWord (I := K × I) M)=M ∧
      aeBackwardAccesses (aeAccessWord (I := K × I) M)=M-1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.block_entry_ae_readout T U k0 i j a t M hM hb hentry ha ha1 ht ht1 hbudget

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.baseline_separated`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_baseline_separated (t x : ℝ) (ht : 0<t) (ht1 : t≤1/4)
    (hx : |x-baseProbability|≤t/25) : threshold t<x := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.baseline_separated t x ht ht1 hx

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.hidden_separated`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_hidden_separated (t x : ℝ) (ht : 0<t) (ht1 : t≤1/4)
    (hx : |x-hiddenProbability t|≤t/25) : x<threshold t := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.hidden_separated t x ht ht1 hx

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.baseline_ae_decision`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_baseline_ae_decision {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (T : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ)
    (k0 : K) (i j : I) (t : ℝ) (M : ℕ) (hM : 2≤M)
    (hb : BlockEncoding T U (encodingFiber k0) (encodingFiber k0) 1 (t/100))
    (hentry : T i j=(4/5 : ℂ)) (ht : 0<t) (ht1 : t≤1/4) (hbudget : 1024/t≤(M : ℝ)) :
    let L := aeLaw M U (k0,j) {(k0,i)} hb.unitary hM
    (∑ z ∈ Finset.univ.filter (fun z : Fin M => threshold t<aeEstimate M z),L.prob z)≥8/Real.pi^2 ∧
      aeForwardAccesses (aeAccessWord (I := K × I) M)=M ∧
      aeBackwardAccesses (aeAccessWord (I := K × I) M)=M-1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.baseline_ae_decision T U k0 i j t M hM hb hentry ht ht1 hbudget

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.hidden_ae_decision`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_hidden_ae_decision {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (T : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ)
    (k0 : K) (i j : I) (t : ℝ) (M : ℕ) (hM : 2≤M)
    (hb : BlockEncoding T U (encodingFiber k0) (encodingFiber k0) 1 (t/100))
    (hentry : T i j=((4/(5*(1+2*t)) : ℝ) : ℂ))
    (ht : 0<t) (ht1 : t≤1/4) (hbudget : 1024/t≤(M : ℝ)) :
    let L := aeLaw M U (k0,j) {(k0,i)} hb.unitary hM
    (∑ z ∈ Finset.univ.filter (fun z : Fin M => aeEstimate M z<threshold t),L.prob z)≥8/Real.pi^2 ∧
      aeForwardAccesses (aeAccessWord (I := K × I) M)=M ∧
      aeBackwardAccesses (aeAccessWord (I := K × I) M)=M-1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.hidden_ae_decision T U k0 i j t M hM hb hentry ht ht1 hbudget

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.dyadic_readout_budget`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_dyadic_readout_budget (k : ℕ) (hk : 2≤k) :
    0<dyadicTau k ∧ dyadicTau k≤1/4 ∧ 2≤aeReadoutGrid k ∧
      (aeReadoutGrid k : ℝ)=1024/dyadicTau k := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadic_readout_budget k hk

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.baseline_dyadic_decision`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_baseline_dyadic_decision {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (T : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ)
    (k0 : K) (i j : I) (k : ℕ) (hk : 2≤k)
    (hb : BlockEncoding T U (encodingFiber k0) (encodingFiber k0) 1 (dyadicTau k/100))
    (hentry : T i j=(4/5 : ℂ)) :
    let hM := (dyadic_readout_budget k hk).2.2.1
    let L := aeLaw (aeReadoutGrid k) U (k0,j) {(k0,i)} hb.unitary hM
    (∑ z ∈ Finset.univ.filter (fun z : Fin (aeReadoutGrid k) => threshold (dyadicTau k)<aeEstimate (aeReadoutGrid k) z),L.prob z)≥8/Real.pi^2 ∧
      aeForwardAccesses (aeAccessWord (I := K × I) (aeReadoutGrid k))=aeReadoutGrid k ∧
      aeBackwardAccesses (aeAccessWord (I := K × I) (aeReadoutGrid k))=aeReadoutGrid k-1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.baseline_dyadic_decision T U k0 i j k hk hb hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.hidden_dyadic_decision`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_hidden_dyadic_decision {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (T : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ)
    (k0 : K) (i j : I) (k : ℕ) (hk : 2≤k)
    (hb : BlockEncoding T U (encodingFiber k0) (encodingFiber k0) 1 (dyadicTau k/100))
    (hentry : T i j=((4/(5*(1+2*dyadicTau k)) : ℝ) : ℂ)) :
    let hM := (dyadic_readout_budget k hk).2.2.1
    let L := aeLaw (aeReadoutGrid k) U (k0,j) {(k0,i)} hb.unitary hM
    (∑ z ∈ Finset.univ.filter (fun z : Fin (aeReadoutGrid k) => aeEstimate (aeReadoutGrid k) z<threshold (dyadicTau k)),L.prob z)≥8/Real.pi^2 ∧
      aeForwardAccesses (aeAccessWord (I := K × I) (aeReadoutGrid k))=aeReadoutGrid k ∧
      aeBackwardAccesses (aeAccessWord (I := K × I) (aeReadoutGrid k))=aeReadoutGrid k-1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.hidden_dyadic_decision T U k0 i j k hk hb hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockReadout.ae_access_charge`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputReadout_ae_access_charge {H : Type} [Fintype H] [DecidableEq H]
    (M q : ℕ) (hM : 0<M) :
    aeForwardAccesses (aeAccessWord (I := H) M)*q+
      aeBackwardAccesses (aeAccessWord (I := H) M)*q=(2*M-1)*q := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.ae_access_charge M q hM

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.rationalPhase_norm`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_rationalPhase_norm (t : ℝ) : ‖rationalPhase t‖=1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.rationalPhase_norm t

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.rationalPhase_difference`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_rationalPhase_difference (t s : ℝ) :
    rationalPhase t-rationalPhase s=(2*Complex.I*((t-s : ℝ) : ℂ))/(phaseDen t*phaseDen s) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.rationalPhase_difference t s

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.rationalPhase_separation`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_rationalPhase_separation (t s : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1/2)
    (hs : 0 ≤ s) (hs1 : s ≤ 1/2) : |t-s| ≤ (5/8 : ℝ)*‖rationalPhase t-rationalPhase s‖ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.rationalPhase_separation t s ht ht1 hs hs1

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.phaseParameter_bounds`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_phaseParameter_bounds (H : ℕ) (hH : 0<H) (k : Fin H) :
    0 ≤ phaseParameter H k ∧ phaseParameter H k ≤ 1/2 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.phaseParameter_bounds H hH k

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.grid_hit_span`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_grid_hit_span (H : ℕ) (hH : 0<H) (τ : ℝ) (center : ℂ) (i j : Fin H)
    (hi : ‖gridPhase H i-center‖ ≤ 2*Real.sqrt τ)
    (hj : ‖gridPhase H j-center‖ ≤ 2*Real.sqrt τ) :
    |(i.val : ℝ)-(j.val : ℝ)| ≤ 5*(H : ℝ)*Real.sqrt τ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.grid_hit_span H hH τ center i j hi hj

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.grid_ball_visibility`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_grid_ball_visibility (H : ℕ) (hH : 0<H) (τ : ℝ) (center : ℂ) :
    ((ballHits H τ center).card : ℝ)/(H : ℝ) ≤ 5*Real.sqrt τ+1/(H : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.grid_ball_visibility H hH τ center

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.actualSupport_eq`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_actualSupport_eq {N : ℕ} (w : Fin N) (z u : ℂ) (hu : ‖u‖=1) :
    actualSupport w z u=max 1 (star u*(2*z)).re := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.actualSupport_eq w z u hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.gridPhase_norm`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_gridPhase_norm (H : ℕ) (k : Fin H) : ‖gridPhase H k‖=1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.gridPhase_norm H k

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.spikePoint_norm`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_spikePoint_norm (H : ℕ) (τ : ℝ) (k : Fin H) (hτ : 0 ≤ τ) :
    ‖spikePoint H τ k‖=(1+2*τ)/2 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.spikePoint_norm H τ k hτ

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.spikePoint_normSq_le_one`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_spikePoint_normSq_le_one (H : ℕ) (τ : ℝ) (k : Fin H) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) :
    Complex.normSq (spikePoint H τ k) ≤ 1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.spikePoint_normSq_le_one H τ k hτ hτ1

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.spike_actual_maximum`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_spike_actual_maximum {H N : ℕ} (w : Fin N) (τ : ℝ) (k : Fin H) (hτ : 0 ≤ τ) :
    IsGreatest ((fun a : ℂ => ‖a‖) '' Qatlib.Foundations.OpCalculus.ContourCalc.matrixNumericalRange (target w (spikePoint H τ k))) (1+2*τ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.spike_actual_maximum w τ k hτ

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.spike_support_value`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_spike_support_value {H N : ℕ} (w : Fin N) (τ : ℝ) (k : Fin H) (u : ℂ) (hu : ‖u‖=1) :
    actualSupport w (spikePoint H τ k) u=max 1 ((1+2*τ)*(star u*gridPhase H k).re) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.spike_support_value w τ k u hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.visible_in_ball`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_visible_in_ball {H N : ℕ} (w : Fin N) (τ : ℝ) (hτ : 0 ≤ τ) (k : Fin H)
    (u : ℂ) (hu : ‖u‖=1) (hv : 1<actualSupport w (spikePoint H τ k) u) :
    k∈ballHits H τ u := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.visible_in_ball w τ hτ k u hu hv

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.label_decode_exact`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_label_decode_exact {H N : ℕ} (τ : ℝ) (normal : ℝ → ℂ) (h : Fin H × Fin N) (a : ℝ)
    (hu : ‖normal a‖=1) :
    decodeLabel H τ (normal a) (labelResponse τ normal h a)=
      actualSupport h.2 (spikePoint H τ h.1) (normal a) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.label_decode_exact τ normal h a hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.label_outside_ball`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_label_outside_ball {H N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (normal : ℝ → ℂ)
    (h : Fin H × Fin N) (a : ℝ) (hu : ‖normal a‖=1) (hn : h.1∉ballHits H τ (normal a)) :
    labelResponse τ normal h a=0 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.label_outside_ball τ hτ normal h a hu hn

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.joint_ball_visibility`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_joint_ball_visibility (H : ℕ) (hH : 0<H) (N : ℕ) (hN : 0<N) (τ : ℝ) (center : ℂ) :
    (∑ h∈Finset.univ.filter (fun h : Fin H × Fin N => h.1∈ballHits H τ center),
      (Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.jointMarkedPrior (Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.markLaw H hH) N hN).prob h) ≤
      5*Real.sqrt τ+1/(H : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.joint_ball_visibility H hH N hN τ center

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.rational_family_support_hybrid`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_rational_family_support_hybrid {W : Type} [Fintype W] [DecidableEq W]
    (H : ℕ) (hH : 0<H) (N : ℕ) (hN : 0<N) (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.Program (queryDim W N) (H+1))
    (ρ : Operator (queryDim W N)) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re=1)
    (s : ℕ) (hc : ∀ p : Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.Path P, (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathCharge P p).2 ≤ s) :
    (∑ hp,|(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw (Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.jointMarkedPrior (Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.markLaw H hH) N hN)
      (fun h => Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathLaw
        (fun mode => Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.oracleChannel (finiteOracle W h.2 (spikePoint H τ h.1) mode)
          (finiteOracle_unitary W h.2 (spikePoint H τ h.1) (spikePoint_normSq_le_one H τ h.1 hτ hτ1) mode))
        (labelResponse τ normal h) P ρ hρ htrace)).prob hp-
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw (Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.jointMarkedPrior (Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.markLaw H hH) N hN)
        (fun _ => Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathLaw
          (fun mode => Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.oracleChannel (finiteBaseline W N mode) (finiteBaseline_unitary W N hN mode))
          (fun _ => 0) P ρ hρ htrace)).prob hp|)/2 ≤
      4*(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.queryDepth P : ℝ)/Real.sqrt N+(s : ℝ)*(5*Real.sqrt τ+1/(H : ℝ)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.rational_family_support_hybrid H hH N hN τ hτ hτ1 normal hnormal P ρ hρ htrace s hc

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.MarkedHalmos.decode_zero_is_baseline`; all original parameters and hypotheses are retained. -/
theorem contract_RationalPhaseSupport_decode_zero_is_baseline {H N : ℕ} (w : Fin N) (τ : ℝ) (u : ℂ) (hu : ‖u‖=1) :
    decodeLabel H τ u 0=actualSupport w 0 u := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos.decode_zero_is_baseline w τ u hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.supportBits_accuracy`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportBits_supportBits_accuracy (b : ℕ) (a x : ℝ) (hx : -2 ≤ x) (hx1 : x ≤ 2) :
    |supportValue b (supportBits b a x)-x|<1/(2 : ℝ)^b := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.supportBits_accuracy b a x hx hx1

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precision_support_interval`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportBits_precision_support_interval (t : ℕ) (ht : 2 ≤ t) (w : Fin (precisionMarks t))
    (k : Fin t) (u : ℂ) (hu : ‖u‖=1) :
    0 ≤ actualSupport w (spikePoint t (precisionTau t) k) u ∧
      actualSupport w (spikePoint t (precisionTau t) k) u ≤ 3/2 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precision_support_interval t ht w k u hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.dyadic_support_accuracy`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportBits_dyadic_support_accuracy (k : ℕ) (hk : 1 ≤ k) (w : Fin (precisionMarks (2^k)))
    (j : Fin (2^k)) (a : ℝ) (u : ℂ) (hu : ‖u‖=1) :
    |supportValue (2*k+7) (supportBits (2*k+7) a
        (actualSupport w (spikePoint (2^k) (precisionTau (2^k)) j) u))-
      actualSupport w (spikePoint (2^k) (precisionTau (2^k)) j) u|<precisionTau (2^k)/100 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.dyadic_support_accuracy k hk w j a u hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.baseline_support_accuracy`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportBits_baseline_support_accuracy (b : ℕ) {N : ℕ} (w : Fin N) (a : ℝ) (u : ℂ) (hu : ‖u‖=1) :
    |supportValue b (supportBits b a (actualSupport w 0 u))-actualSupport w 0 u|<1/(2 : ℝ)^b := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.baseline_support_accuracy b w a u hu

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.no_polynomial_rounded_point_constructor`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportBits_no_polynomial_rounded_point_constructor (W : ℕ → Type)
    [∀ k,Fintype (W k)] [∀ k,DecidableEq (W k)]
    (normal : ℕ → ℝ → ℂ) (hnormal : ∀ k a,‖normal k a‖=1)
    (P : ∀ k,Program (queryDim (W k) (precisionMarks (2^k))) (2^(2*k+10)))
    (words : ∀ k,Path (P k) → List (OutputGate (queryDim (W k) (precisionMarks (2^k)))))
    (φ : ∀ k,Path (P k) → System (precisionMarks (2^k)) → Fin (queryDim (W k) (precisionMarks (2^k))))
    (r0 : ∀ k,Fin (queryDim (W k) (precisionMarks (2^k))))
    (quse s : ℕ → ℕ)
    (hq : ∀ k p,wordQueries (words k p) ≤ quse k)
    (hs : ∀ k p,(pathCharge (P k) p).2 ≤ s k)
    (hc : ∀ k (hk : 1 ≤ k),precisionPromise (W k) (2^k) (precision_two_pow k hk)
      (2^(2*k+10)) (supportBits (2*k+7)) (normal k) (P k) (words k) (φ k) (r0 k))
    (C : ℝ) (d K : ℕ)
    (hpoly : ∀ k,K ≤ k → ((queryDepth (P k)+quse k+s k : ℕ) : ℝ) ≤ C*(k : ℝ)^d) : False := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.no_polynomial_rounded_point_constructor W normal hnormal P words φ r0 quse s hq hs hc C d K hpoly

end QatlibTests.OQAccessLower3
