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
namespace QatlibTests.OQAccessLower2
open Matrix Qatlib.Foundations.PureStateMath Qatlib.Concepts.AmplitudeCore.PreparedReadout Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MonteCarloMean.FinDistBounds Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Papers.CrouzeixLS26.AccessLower.Coordinate Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointAmplify Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Papers.CrouzeixLS26.AccessLower Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling Qatlib.Papers.CrouzeixLS26.AccessLower.ConstructorReadout Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.decision_joint_budget`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputSupportLower_decision_joint_budget {H T : Type} [Fintype H] [DecidableEq H] [Fintype T] [DecidableEq T]
    (μ : FinDist H) (p0 : FinDist T) (p : H → FinDist T) (vote : T → Bool) (δ : ℝ)
    (hb : (∑ t∈Finset.univ.filter (fun t => vote t≠true),p0.prob t) ≤ 1/3)
    (hh : ∀ h,(∑ t∈Finset.univ.filter (fun t => vote t≠false),(p h).prob t) ≤ 1/3)
    (hj : (∑ ht,|(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw μ (fun _ => p0)).prob ht-
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw μ p).prob ht|)/2 ≤ δ) : 1/3 ≤ δ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.decision_joint_budget μ p0 p vote δ hb hh hj

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.literalOutput_baseline_entry`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputSupportLower_literalOutput_baseline_entry {N : ℕ} (w : Fin N) :
    literalOutput w 0 (.inl false) (.inl true)=(4/5 : ℂ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.literalOutput_baseline_entry w

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.literalOutput_hidden_entry`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputSupportLower_literalOutput_hidden_entry {H N : ℕ} (w : Fin N) (k : Fin H) (τ : ℝ) (hτ : 0 ≤ τ) :
    literalOutput w (spikePoint H τ k) (.inl false) (.inl true)=((4/(5*(1+2*τ)) : ℝ) : ℂ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.literalOutput_hidden_entry w k τ hτ

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.familyOracle_unitary`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputSupportLower_familyOracle_unitary (W : Type) [Fintype W] [DecidableEq W] {H N : ℕ}
    (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1/4) (h : Fin H × Fin N) (mode : Bool) :
    familyOracle W τ h mode∈Matrix.unitaryGroup (Fin (queryDim W N)) ℂ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.familyOracle_unitary W τ hτ hτ1 h mode

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.literal_block_output_budget`; all original parameters and hypotheses are retained. -/
theorem contract_BlockOutputSupportLower_literal_block_output_budget (W : Type) [Fintype W] [DecidableEq W]
    (H : ℕ) (hH : 0<H) (N : ℕ) (hN : 0<N) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W N) (H+1))
    (words : Path P → List (OutputGate (queryDim W N)))
    (φ : Path P → System N → Fin (queryDim W N)) (r0 : Fin (queryDim W N))
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ)) (quse s : ℕ)
    (hq : ∀ p,wordQueries (words p) ≤ quse) (hs : ∀ p,(pathCharge P p).2 ≤ s)
    (hbase : constructorPromise (finiteBaseline W N) (finiteBaseline_unitary W N hN) (fun _ => 0)
      P words φ (literalOutput (⟨0,hN⟩ : Fin N) 0) τ r0)
    (hhidden : ∀ h : Fin H × Fin N,constructorPromise (familyOracle W τ h)
      (familyOracle_unitary W τ hτ.le hτ1 h) (labelResponse τ normal h)
      P words φ (literalOutput h.2 (spikePoint H τ h.1)) τ r0) :
    1/3 ≤ 4*((1001*(queryDepth P+n*quse) : ℕ) : ℝ)/Real.sqrt N+
      ((1001*s : ℕ) : ℝ)*(5*Real.sqrt τ+1/(H : ℝ)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.literal_block_output_budget W H hH N hN τ hτ hτ1 normal hnormal P words φ r0 n hn hbudget quse s hq hs hbase hhidden

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.indicator_sampling_tail`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_indicator_sampling_tail {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (C : X → Prop) [DecidablePred C]
    (τ : ℝ) (hτ : 0<τ) (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ)) :
    p.probEvent (L := n) (fun ω => τ/3 < |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (indicator C) ω-p.expect (indicator C)|) ≤ 9/64 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.indicator_sampling_tail p C τ hτ n hn hbudget

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.baseline_samples_separated`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_baseline_samples_separated (τ μ x : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (hμ : |μ-Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.baseProbability| ≤ 3*(τ/100)) (hx : |x-μ| ≤ τ/3) :
    Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.threshold τ<x := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.baseline_samples_separated τ μ x hτ hτ1 hμ hx

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.hidden_samples_separated`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_hidden_samples_separated (τ μ x : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (hμ : |μ-Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.hiddenProbability τ| ≤ 3*(τ/100)) (hx : |x-μ| ≤ τ/3) :
    x<Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.threshold τ := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.hidden_samples_separated τ μ x hτ hτ1 hμ hx

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.baseline_sampling_error`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_baseline_sampling_error {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (C : X → Prop) [DecidablePred C]
    (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4) (n : ℕ) (hn : 0<n)
    (hbudget : 16/τ^2 ≤ (n : ℝ))
    (hmean : |p.expect (indicator C)-Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.baseProbability| ≤ 3*(τ/100)) :
    p.probEvent (L := n) (fun ω => sampleVote τ C ω=false) ≤ 9/64 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.baseline_sampling_error p C τ hτ hτ1 n hn hbudget hmean

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.hidden_sampling_error`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_hidden_sampling_error {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (C : X → Prop) [DecidablePred C]
    (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4) (n : ℕ) (hn : 0<n)
    (hbudget : 16/τ^2 ≤ (n : ℝ))
    (hmean : |p.expect (indicator C)-Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.hiddenProbability τ| ≤ 3*(τ/100)) :
    p.probEvent (L := n) (fun ω => sampleVote τ C ω=true) ≤ 9/64 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.hidden_sampling_error p C τ hτ hτ1 n hn hbudget hmean

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.sampleLaw_indicator`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_sampleLaw_indicator {D : ℕ} (O : Bool → Operator D)
    (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (r b : Fin D)
    (gs : List (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputGate D)) :
    (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.sampleLaw O hO r gs).expect (indicator (fun x => x=b))=
      Complex.normSq (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.wordMatrix O gs b r) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.sampleLaw_indicator O hO r b gs

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.block_sample_mean`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_block_sample_mean {D : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ)
    (φ : I → Fin D) (gs : List (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputGate D))
    (T : Matrix I I ℂ) (i j : I) (a ε : ℝ)
    (hb : BlockEncoding T (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.wordMatrix O gs) (basisFrame φ) (basisFrame φ) 1 ε)
    (hentry : T i j=(a : ℂ)) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hε1 : ε ≤ 1) :
    |(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.sampleLaw O hO (φ j) gs).expect (indicator (fun x => x=φ i))-a^2| ≤ 3*ε := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.block_sample_mean O hO φ gs T i j a ε hb hentry ha ha1 hε1

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.baseline_block_sampling_error`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_baseline_block_sampling_error {D : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ)
    (φ : I → Fin D) (gs : List (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputGate D))
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ))
    (hb : BlockEncoding T (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.wordMatrix O gs) (basisFrame φ) (basisFrame φ) 1 (τ/100))
    (hentry : T i j=(4/5 : ℂ)) :
    (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.sampleLaw O hO (φ j) gs).probEvent (L := n)
      (fun ω => sampleVote τ (fun x => x=φ i) ω=false) ≤ 9/64 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.baseline_block_sampling_error O hO φ gs T i j τ hτ hτ1 n hn hbudget hb hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.hidden_block_sampling_error`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_hidden_block_sampling_error {D : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ)
    (φ : I → Fin D) (gs : List (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputGate D))
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ))
    (hb : BlockEncoding T (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.wordMatrix O gs) (basisFrame φ) (basisFrame φ) 1 (τ/100))
    (hentry : T i j=(((4/(5*(1+2*τ)) : ℝ)) : ℂ)) :
    (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.sampleLaw O hO (φ j) gs).probEvent (L := n)
      (fun ω => sampleVote τ (fun x => x=φ i) ω=true) ≤ 9/64 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.hidden_block_sampling_error O hO φ gs T i j τ hτ hτ1 n hn hbudget hb hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.sampleVote_partition`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_sampleVote_partition {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (τ : ℝ) (C : X → Prop) [DecidablePred C] (n : ℕ) :
    p.probEvent (L := n) (fun ω => sampleVote τ C ω=true)+
      p.probEvent (L := n) (fun ω => sampleVote τ C ω=false)=1 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.sampleVote_partition p τ C n

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.constructor_repeat_expect`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_constructor_repeat_expect {D R : ℕ} (O : Bool → Operator D)
    (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (r : Path P → Fin D)
    (n : ℕ) (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1)
    (E : Path P × (Fin n → Fin D) → Prop) [DecidablePred E] :
    (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
      (bind P (fun p => repeatReadout R (r p) (words p) n)) ρ hρ ht).expect
        (indicator (fun q => E ((constructorReadoutEquiv P words r n).symm q)))=
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw
        (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S P ρ hρ ht)
        (fun p => tupleLaw (sampleLaw O hO (r p) (words p)) n)).expect (indicator E) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.constructor_repeat_expect O hO S P words r n ρ hρ ht E

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.constructor_vote_success`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_constructor_vote_success {D R : ℕ} {I : Type}
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (i j : I) (τ : ℝ) (n : ℕ) (truth : Bool)
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1)
    (G : Finset (Path P))
    (hG : 2/3 ≤ ∑ p∈G,(pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S P ρ hρ ht).prob p)
    (hgood : ∀ p∈G,4/5 ≤ (sampleLaw O hO (φ p j) (words p)).probEvent (L := n)
      (fun ω => sampleVote τ (fun b => b=φ p i) ω=truth)) :
    8/15 ≤ (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
      (bind P (fun p => repeatReadout R (φ p j) (words p) n)) ρ hρ ht).expect
        (indicator (fun q => outputVote τ P words φ i j n q=truth)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.constructor_vote_success O hO S P words φ i j τ n truth ρ hρ ht G hG hgood

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.baseline_constructor_success`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_baseline_constructor_success {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1)
    (G : Finset (Path P))
    (hG : 2/3 ≤ ∑ p∈G,(pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S P ρ hρ ht).prob p)
    (hgood : ∀ p∈G,BlockEncoding T (wordMatrix O (words p))
      (basisFrame (φ p)) (basisFrame (φ p)) 1 (τ/100))
    (hentry : T i j=(4/5 : ℂ)) :
    8/15 ≤ (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
      (bind P (fun p => repeatReadout R (φ p j) (words p) n)) ρ hρ ht).expect
        (indicator (fun q => outputVote τ P words φ i j n q=true)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.baseline_constructor_success O hO S P words φ T i j τ hτ hτ1 n hn hbudget ρ hρ ht G hG hgood hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.hidden_constructor_success`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_hidden_constructor_success {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1)
    (G : Finset (Path P))
    (hG : 2/3 ≤ ∑ p∈G,(pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S P ρ hρ ht).prob p)
    (hgood : ∀ p∈G,BlockEncoding T (wordMatrix O (words p))
      (basisFrame (φ p)) (basisFrame (φ p)) 1 (τ/100))
    (hentry : T i j=(((4/(5*(1+2*τ)) : ℝ)) : ℂ)) :
    8/15 ≤ (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
      (bind P (fun p => repeatReadout R (φ p j) (words p) n)) ρ hρ ht).expect
        (indicator (fun q => outputVote τ P words φ i j n q=false)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.hidden_constructor_success O hO S P words φ T i j τ hτ hτ1 n hn hbudget ρ hρ ht G hG hgood hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.baseline_majority_error`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_baseline_majority_error {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ)) (r0 : Fin D)
    (G : Finset (Path P))
    (hG : 2/3 ≤ ∑ p∈G,(preparedLaw (fun mode => unitaryChannel (O mode) (hO mode)) S r0 P).prob p)
    (hgood : ∀ p∈G,BlockEncoding T (wordMatrix O (words p))
      (basisFrame (φ p)) (basisFrame (φ p)) 1 (τ/100))
    (hentry : T i j=(4/5 : ℂ))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1) :
    let C := bind P (fun p => repeatReadout R (φ p j) (words p) n)
    (∑ q∈Finset.univ.filter (fun q => programMajority r0 C (outputVote τ P words φ i j n) q≠true),
      (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
        (repeatPrepared r0 C 1001) ρ hρ ht).prob q) ≤ 1/3 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.baseline_majority_error O hO S P words φ T i j τ hτ hτ1 n hn hbudget r0 G hG hgood hentry ρ hρ ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.hidden_majority_error`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_hidden_majority_error {D R : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (O : Bool → Operator D) (hO : ∀ mode,O mode∈Matrix.unitaryGroup (Fin D) ℂ) (S : ℝ → Fin R)
    (P : Program D R) (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (T : Matrix I I ℂ) (i j : I) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ)) (r0 : Fin D)
    (G : Finset (Path P))
    (hG : 2/3 ≤ ∑ p∈G,(preparedLaw (fun mode => unitaryChannel (O mode) (hO mode)) S r0 P).prob p)
    (hgood : ∀ p∈G,BlockEncoding T (wordMatrix O (words p))
      (basisFrame (φ p)) (basisFrame (φ p)) 1 (τ/100))
    (hentry : T i j=(((4/(5*(1+2*τ)) : ℝ)) : ℂ))
    (ρ : Operator D) (hρ : ρ.PosSemidef) (ht : (Matrix.trace ρ).re=1) :
    let C := bind P (fun p => repeatReadout R (φ p j) (words p) n)
    (∑ q∈Finset.univ.filter (fun q => programMajority r0 C (outputVote τ P words φ i j n) q≠false),
      (pathLaw (fun mode => unitaryChannel (O mode) (hO mode)) S
        (repeatPrepared r0 C 1001) ρ hρ ht).prob q) ≤ 1/3 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.hidden_majority_error O hO S P words φ T i j τ hτ hτ1 n hn hbudget r0 G hG hgood hentry ρ hρ ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.reduction_depth`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_reduction_depth {D R : ℕ} {I : Type} (P : Program D R)
    (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (j : I) (n quse : ℕ) (r0 : Fin D) (hq : ∀ p,wordQueries (words p) ≤ quse) :
    queryDepth (reductionProgram P words φ j n r0) ≤ 1001*(queryDepth P+n*quse) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.reduction_depth P words φ j n quse r0 hq

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.reduction_support_cap`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_reduction_support_cap {D R : ℕ} {I : Type} (P : Program D R)
    (words : Path P → List (OutputGate D)) (φ : Path P → I → Fin D)
    (j : I) (n s : ℕ) (r0 : Fin D) (hs : ∀ p,(pathCharge P p).2 ≤ s) :
    ∀ q : Path (reductionProgram P words φ j n r0),
      (pathCharge (reductionProgram P words φ j n r0) q).2 ≤ 1001*s := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.reduction_support_cap P words φ j n s r0 hs

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.dyadic_sampling_budget`; all original parameters and hypotheses are retained. -/
theorem contract_BlockSamplingReadout_dyadic_sampling_budget (k : ℕ) (hk : 2 ≤ k) :
    0<Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadicTau k ∧ Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadicTau k ≤ 1/4 ∧
      0<samplingGrid k ∧ 16/(Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadicTau k)^2 ≤ (samplingGrid k : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.dyadic_sampling_budget k hk

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.ConstructorReadout.randomized_constructor_readout`; all original parameters and hypotheses are retained. -/
theorem contract_ConstructorReadout_randomized_constructor_readout {D K I : Type}
    [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (μ : FinDist D) (U : D → Matrix (K × I) (K × I) ℂ)
    (hU : ∀ d, U d ∈ Matrix.unitaryGroup (K × I) ℂ) (G : Finset D) (hG : 2/3≤∑ d∈G,μ.prob d)
    (T : Matrix I I ℂ) (k0 : K) (i j : I) (k : ℕ) (hk : 2≤k) (truth : Bool)
    (hgood : ∀ d∈G, Qatlib.Concepts.BlockEncoding.BlockEncoding T (U d) (encodingFiber k0) (encodingFiber k0)
      1 (Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadicTau k/100))
    (hentry : T i j=(if truth then (4/5 : ℂ) else
      ((4/(5*(1+2*Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadicTau k)) : ℝ) : ℂ))) :
    let M := Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.aeReadoutGrid k
    let hM := (Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadic_readout_budget k hk).2.2.1
    let L := Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw μ (fun d => aeLaw M (U d) (k0,j) {(k0,i)} (hU d) hM)
    L.probEvent (L := 1001) (fun ω => Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg
      (indicator (fun dz : D × Fin M => aeVote (Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadicTau k) M dz.2=truth)) ω≤1/2)≤1/3 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.ConstructorReadout.randomized_constructor_readout μ U hU G hG T k0 i j k hk truth hgood hentry

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.ConstructorReadout.repeated_access_charge`; all original parameters and hypotheses are retained. -/
theorem contract_ConstructorReadout_repeated_access_charge {H : Type} [Fintype H] [DecidableEq H]
    (M qpre quse : ℕ) (hM : 0<M) :
    (∑ _ : Fin 1001, (qpre+aeForwardAccesses (aeAccessWord (I := H) M)*quse+
      aeBackwardAccesses (aeAccessWord (I := H) M)*quse))=1001*(qpre+(2*M-1)*quse) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.ConstructorReadout.repeated_access_charge M qpre quse hM

end QatlibTests.OQAccessLower2
