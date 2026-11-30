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
namespace QatlibTests.OQAccessLower5
open Matrix Qatlib.Foundations.PureStateMath Qatlib.Concepts.AmplitudeCore.PreparedReadout Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MonteCarloMean.FinDistBounds Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Papers.CrouzeixLS26.AccessLower.Coordinate Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointAmplify Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Papers.CrouzeixLS26.AccessLower Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling Qatlib.Papers.CrouzeixLS26.AccessLower.ConstructorReadout Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.slack_constructor_vote_success`; all original parameters and hypotheses are retained. -/
theorem contract_BudgetSamplingReadout_slack_constructor_vote_success {D R : ℕ} {I : Type}
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (i j : I) (τ : ℝ) (n : ℕ) (truth : Bool)
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1)
    (G : Finset (Path P))
    (hG : 5/8 ≤ ∑ p∈G,(pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S P ρ hρ ht).prob p)
    (hgood : ∀ p∈G,55/64 ≤ (sampleLaw O hO (φ p j) (words p)).probEvent (L := n)
      (fun ω => sampleVote τ (fun b => b=φ p i) ω=truth)) :
    8/15 ≤ (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
      (bind P (fun p => repeatReadout R (φ p j) (words p) n)) ρ hρ ht).expect
        (indicator (fun q => outputVote τ P words φ i j n q=truth)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.slack_constructor_vote_success O hO S P words φ i j τ n truth ρ hρ ht G hG hgood

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.slack_baseline_constructor_success`; all original parameters and hypotheses are retained. -/
theorem contract_BudgetSamplingReadout_slack_baseline_constructor_success {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1)
    (G : Finset (Path P))
    (hG : 5/8 ≤ ∑ p∈G,(pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S P ρ hρ ht).prob p)
    (hgood : ∀ p∈G,BlockEncoding T (wordMatrix O (words p))
      (basisFrame (φ p)) (basisFrame (φ p)) 1 (τ/100))
    (hentry : T i j=(4/5 : ℂ)) :
    8/15 ≤ (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
      (bind P (fun p => repeatReadout R (φ p j) (words p) n)) ρ hρ ht).expect
        (indicator (fun q => outputVote τ P words φ i j n q=true)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.slack_baseline_constructor_success O hO S P words φ T i j τ hτ hτ1 n hn hbudget ρ hρ ht G hG hgood hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.slack_hidden_constructor_success`; all original parameters and hypotheses are retained. -/
theorem contract_BudgetSamplingReadout_slack_hidden_constructor_success {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1)
    (G : Finset (Path P))
    (hG : 5/8 ≤ ∑ p∈G,(pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S P ρ hρ ht).prob p)
    (hgood : ∀ p∈G,BlockEncoding T (wordMatrix O (words p))
      (basisFrame (φ p)) (basisFrame (φ p)) 1 (τ/100))
    (hentry : T i j=(((4/(5*(1+2*τ)) : ℝ)) : ℂ)) :
    8/15 ≤ (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
      (bind P (fun p => repeatReadout R (φ p j) (words p) n)) ρ hρ ht).expect
        (indicator (fun q => outputVote τ P words φ i j n q=false)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.slack_hidden_constructor_success O hO S P words φ T i j τ hτ hτ1 n hn hbudget ρ hρ ht G hG hgood hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.slack_baseline_majority_error`; all original parameters and hypotheses are retained. -/
theorem contract_BudgetSamplingReadout_slack_baseline_majority_error {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ)) (r0 : Fin D)
    (G : Finset (Path P))
    (hG : 5/8 ≤ ∑ p∈G,(preparedLaw (fun mode => unitaryChannel (O mode) (hO mode)) S r0 P).prob p)
    (hgood : ∀ p∈G,BlockEncoding T (wordMatrix O (words p))
      (basisFrame (φ p)) (basisFrame (φ p)) 1 (τ/100))
    (hentry : T i j=(4/5 : ℂ))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1) :
    let C := bind P (fun p => repeatReadout R (φ p j) (words p) n)
    (∑ q∈Finset.univ.filter (fun q => programMajority r0 C (outputVote τ P words φ i j n) q≠true),
      (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
        (repeatPrepared r0 C 1001) ρ hρ ht).prob q) ≤ 1/3 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.slack_baseline_majority_error O hO S P words φ T i j τ hτ hτ1 n hn hbudget r0 G hG hgood hentry ρ hρ ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.slack_hidden_majority_error`; all original parameters and hypotheses are retained. -/
theorem contract_BudgetSamplingReadout_slack_hidden_majority_error {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ)) (r0 : Fin D)
    (G : Finset (Path P))
    (hG : 5/8 ≤ ∑ p∈G,(preparedLaw (fun mode => unitaryChannel (O mode) (hO mode)) S r0 P).prob p)
    (hgood : ∀ p∈G,BlockEncoding T (wordMatrix O (words p))
      (basisFrame (φ p)) (basisFrame (φ p)) 1 (τ/100))
    (hentry : T i j=(((4/(5*(1+2*τ)) : ℝ)) : ℂ))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1) :
    let C := bind P (fun p => repeatReadout R (φ p j) (words p) n)
    (∑ q∈Finset.univ.filter (fun q => programMajority r0 C (outputVote τ P words φ i j n) q≠false),
      (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
        (repeatPrepared r0 C 1001) ρ hρ ht).prob q) ≤ 1/3 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.slack_hidden_majority_error O hO S P words φ T i j τ hτ hτ1 n hn hbudget r0 G hG hgood hentry ρ hρ ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.slack_literal_block_output_budget`; all original parameters and hypotheses are retained. -/
theorem contract_BudgetSamplingReadout_slack_literal_block_output_budget (W : Type) [Fintype W] [DecidableEq W]
    (H : ℕ) (hH : 0<H) (N : ℕ) (hN : 0<N) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W N) (H+1))
    (words : Path P → List (OutputGate (queryDim W N)))
    (φ : Path P → System N → Fin (queryDim W N)) (r0 : Fin (queryDim W N))
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ)) (quse s : ℕ)
    (hq : ∀ p,wordQueries (words p) ≤ quse) (hs : ∀ p,(pathCharge P p).2 ≤ s)
    (hbase : slackConstructorPromise (finiteBaseline W N) (finiteBaseline_unitary W N hN) (fun _ => 0)
      P words φ (literalOutput (⟨0,hN⟩ : Fin N) 0) τ r0)
    (hhidden : ∀ h : Fin H × Fin N,slackConstructorPromise (familyOracle W τ h)
      (familyOracle_unitary W τ hτ.le hτ1 h) (labelResponse τ normal h)
      P words φ (literalOutput h.2 (spikePoint H τ h.1)) τ r0) :
    1/3 ≤ 4*((1001*(queryDepth P+n*quse) : ℕ) : ℝ)/Real.sqrt N+
      ((1001*s : ℕ) : ℝ)*(5*Real.sqrt τ+1/(H : ℝ)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.slack_literal_block_output_budget W H hH N hN τ hτ hτ1 normal hnormal P words φ r0 n hn hbudget quse s hq hs hbase hhidden

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.source_precision_cost_lower`; all original parameters and hypotheses are retained. -/
theorem contract_FrozenOutputWordTransport_source_precision_cost_lower (W : Type) [Fintype W] [DecidableEq W]
    (t : ℕ) (ht : 2 ≤ t) (R : ℕ) (encode : ℝ → ℝ → Fin R)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W (precisionMarks t)) R)
    (cs : Path P → List (AdjointStep (Fin (queryDim W (precisionMarks t)))))
    (L Rf : Path P → Matrix (Fin (queryDim W (precisionMarks t))) (System (precisionMarks t)) ℂ)
    (r0 : Fin (queryDim W (precisionMarks t))) (quse s : ℕ)
    (hq : ∀ p,adjointQueryCount (cs p) ≤ quse) (hs : ∀ p,(pathCharge P p).2 ≤ s)
    (hc : sourcePrecisionPromise W t ht R encode normal P cs L Rf r0) :
    (t : ℝ)/192192 ≤ ((queryDepth P+quse+s : ℕ) : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.source_precision_cost_lower W t ht R encode normal hnormal P cs L Rf r0 quse s hq hs hc

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.no_polynomial_source_constructor`; all original parameters and hypotheses are retained. -/
theorem contract_FrozenOutputWordTransport_no_polynomial_source_constructor (W : ℕ → Type)
    [∀ k,Fintype (W k)] [∀ k,DecidableEq (W k)]
    (normal : ℕ → ℝ → ℂ) (hnormal : ∀ k a,‖normal k a‖=1)
    (P : ∀ k,Program (queryDim (W k) (precisionMarks (2^k))) (2^(2*k+10)))
    (cs : ∀ k,Path (P k) → List (AdjointStep (Fin (queryDim (W k) (precisionMarks (2^k))))))
    (L Rf : ∀ k,Path (P k) → Matrix (Fin (queryDim (W k) (precisionMarks (2^k)))) (System (precisionMarks (2^k))) ℂ)
    (r0 : ∀ k,Fin (queryDim (W k) (precisionMarks (2^k))))
    (quse s : ℕ → ℕ)
    (hq : ∀ k p,adjointQueryCount (cs k p) ≤ quse k)
    (hs : ∀ k p,(pathCharge (P k) p).2 ≤ s k)
    (hc : ∀ k (hk : 1 ≤ k),sourcePrecisionPromise (W k) (2^k) (precision_two_pow k hk)
      (2^(2*k+10)) (supportBits (2*k+7)) (normal k) (P k) (cs k) (L k) (Rf k) (r0 k))
    (C : ℝ) (d K : ℕ)
    (hpoly : ∀ k,K ≤ k → ((queryDepth (P k)+quse k+s k : ℕ) : ℝ) ≤ C*(k : ℝ)^d) : False := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.no_polynomial_source_constructor W normal hnormal P cs L Rf r0 quse s hq hs hc C d K hpoly

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.standardSlots_injective`; all original parameters and hypotheses are retained. -/
theorem contract_KnownFrameOutputTransport_standardSlots_injective (W : Type) [Fintype W] [DecidableEq W] (N : ℕ)
    (r0 : Fin (queryDim W N)) : Function.Injective (standardSlots W N r0) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.standardSlots_injective W N r0

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.framed_precision_cost_lower`; all original parameters and hypotheses are retained. -/
theorem contract_KnownFrameOutputTransport_framed_precision_cost_lower (W : Type) [Fintype W] [DecidableEq W]
    (t : ℕ) (ht : 2 ≤ t) (R : ℕ) (encode : ℝ → ℝ → Fin R)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W (precisionMarks t)) R)
    (words : Path P → List (OutputGate (queryDim W (precisionMarks t))))
    (L Rf : Path P → Matrix (Fin (queryDim W (precisionMarks t))) (System (precisionMarks t)) ℂ)
    (r0 : Fin (queryDim W (precisionMarks t))) (quse s : ℕ)
    (hq : ∀ p,wordQueries (words p) ≤ quse) (hs : ∀ p,(pathCharge P p).2 ≤ s)
    (hc : framedPrecisionPromise W t ht R encode normal P words L Rf r0) :
    (t : ℝ)/192192 ≤ ((queryDepth P+quse+s : ℕ) : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.framed_precision_cost_lower W t ht R encode normal hnormal P words L Rf r0 quse s hq hs hc

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.no_polynomial_framed_point_constructor`; all original parameters and hypotheses are retained. -/
theorem contract_KnownFrameOutputTransport_no_polynomial_framed_point_constructor (W : ℕ → Type)
    [∀ k,Fintype (W k)] [∀ k,DecidableEq (W k)]
    (normal : ℕ → ℝ → ℂ) (hnormal : ∀ k a,‖normal k a‖=1)
    (P : ∀ k,Program (queryDim (W k) (precisionMarks (2^k))) (2^(2*k+10)))
    (words : ∀ k,Path (P k) → List (OutputGate (queryDim (W k) (precisionMarks (2^k)))))
    (L Rf : ∀ k,Path (P k) → Matrix (Fin (queryDim (W k) (precisionMarks (2^k)))) (System (precisionMarks (2^k))) ℂ)
    (r0 : ∀ k,Fin (queryDim (W k) (precisionMarks (2^k))))
    (quse s : ℕ → ℕ)
    (hq : ∀ k p,wordQueries (words k p) ≤ quse k)
    (hs : ∀ k p,(pathCharge (P k) p).2 ≤ s k)
    (hc : ∀ k (hk : 1 ≤ k),framedPrecisionPromise (W k) (2^k) (precision_two_pow k hk)
      (2^(2*k+10)) (supportBits (2*k+7)) (normal k) (P k) (words k) (L k) (Rf k) (r0 k))
    (C : ℝ) (d K : ℕ)
    (hpoly : ∀ k,K ≤ k → ((queryDepth (P k)+quse k+s k : ℕ) : ℝ) ≤ C*(k : ℝ)^d) : False := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.no_polynomial_framed_point_constructor W normal hnormal P words L Rf r0 quse s hq hs hc C d K hpoly

end QatlibTests.OQAccessLower5
