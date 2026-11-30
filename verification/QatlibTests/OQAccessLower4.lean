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
namespace QatlibTests.OQAccessLower4
open Matrix Qatlib.Foundations.PureStateMath Qatlib.Concepts.AmplitudeCore.PreparedReadout Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MonteCarloMean.FinDistBounds Qatlib.Concepts.AdaptiveCP.BranchTrace Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Papers.CrouzeixLS26.AccessLower.Coordinate Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Constructor Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointAmplify Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Papers.CrouzeixLS26.AccessLower Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling Qatlib.Papers.CrouzeixLS26.AccessLower.ConstructorReadout Qatlib.Papers.CrouzeixLS26.AccessLower.MarkedHalmos Qatlib.Papers.CrouzeixLS26.AccessLower.SharedOracleInputLower
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precisionMarks_bound`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precisionMarks_bound (t : ℕ) (ht : 2 ≤ t) : t^10 ≤ precisionMarks t := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precisionMarks_bound t ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precisionMarks_pos`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precisionMarks_pos (t : ℕ) (ht : 2 ≤ t) : 0<precisionMarks t := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precisionMarks_pos t ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precisionMarks_add_two`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precisionMarks_add_two (t : ℕ) (ht : 2 ≤ t) : precisionMarks t+2=t^12 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precisionMarks_add_two t ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precisionMarks_sqrt`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precisionMarks_sqrt (t : ℕ) (ht : 2 ≤ t) : (t : ℝ)^5 ≤ Real.sqrt (precisionMarks t) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precisionMarks_sqrt t ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precisionTau_sqrt`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precisionTau_sqrt (t : ℕ) : Real.sqrt (precisionTau t)=1/(t : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precisionTau_sqrt t

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precision_budget`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precision_budget (t : ℕ) (ht : 2 ≤ t) :
    0<precisionTau t ∧ precisionTau t ≤ 1/4 ∧ 0<precisionSamples t ∧
      16/(precisionTau t)^2=(precisionSamples t : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precision_budget t ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precision_cost_of_budget`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precision_cost_of_budget (t q0 quse s : ℕ) (ht : 2 ≤ t)
    (hb : 1/3 ≤ 4*((1001*(q0+precisionSamples t*quse) : ℕ) : ℝ)/Real.sqrt (precisionMarks t)+
      ((1001*s : ℕ) : ℝ)*(5*Real.sqrt (precisionTau t)+1/(t : ℝ))) :
    (t : ℝ)/192192 ≤ ((q0+quse+s : ℕ) : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precision_cost_of_budget t q0 quse s ht hb

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precision_dimensions`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precision_dimensions (t : ℕ) (ht : 2 ≤ t) :
    Fintype.card (System (precisionMarks t))=t^12 ∧
    queryDim Unit (precisionMarks t)=4*t^12 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precision_dimensions t ht

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precision_two_pow`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precision_two_pow (k : ℕ) (hk : 1 ≤ k) : 2 ≤ (2 : ℕ)^k := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precision_two_pow k hk

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precision_dyadic`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precision_dyadic (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (System (precisionMarks (2^k)))=2^(12*k) ∧
    queryDim Unit (precisionMarks (2^k))=2^(12*k+2) ∧
    precisionTau (2^k)=Qatlib.Papers.CrouzeixLS26.AccessLower.BlockReadout.dyadicTau (2*k) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precision_dyadic k hk

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.point_precision_cost_lower`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_point_precision_cost_lower (W : Type) [Fintype W] [DecidableEq W]
    (t : ℕ) (ht : 2 ≤ t) (R : ℕ) (encode : ℝ → ℝ → Fin R)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W (precisionMarks t)) R)
    (words : Path P → List (OutputGate (queryDim W (precisionMarks t))))
    (φ : Path P → System (precisionMarks t) → Fin (queryDim W (precisionMarks t)))
    (r0 : Fin (queryDim W (precisionMarks t))) (quse s : ℕ)
    (hq : ∀ p,wordQueries (words p) ≤ quse) (hs : ∀ p,(pathCharge P p).2 ≤ s)
    (hc : precisionPromise W t ht R encode normal P words φ r0) :
    (t : ℝ)/192192 ≤ ((queryDepth P+quse+s : ℕ) : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.point_precision_cost_lower W t ht R encode normal hnormal P words φ r0 quse s hq hs hc

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.exponential_cost_not_polynomial`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_exponential_cost_not_polynomial (cost : ℕ → ℕ)
    (hlower : ∀ k,1 ≤ k → (2 : ℝ)^k/192192 ≤ (cost k : ℝ))
    (C : ℝ) (d K : ℕ) (hpoly : ∀ k,K ≤ k → (cost k : ℝ) ≤ C*(k : ℝ)^d) : False := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.exponential_cost_not_polynomial cost hlower C d K hpoly

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.no_polynomial_point_constructor`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_no_polynomial_point_constructor (W : ℕ → Type)
    [∀ k,Fintype (W k)] [∀ k,DecidableEq (W k)]
    (R : ℕ → ℕ) (encode : ∀ k,ℝ → ℝ → Fin (R k))
    (normal : ℕ → ℝ → ℂ) (hnormal : ∀ k a,‖normal k a‖=1)
    (P : ∀ k,Program (queryDim (W k) (precisionMarks (2^k))) (R k))
    (words : ∀ k,Path (P k) → List (OutputGate (queryDim (W k) (precisionMarks (2^k)))))
    (φ : ∀ k,Path (P k) → System (precisionMarks (2^k)) → Fin (queryDim (W k) (precisionMarks (2^k))))
    (r0 : ∀ k,Fin (queryDim (W k) (precisionMarks (2^k))))
    (quse s : ℕ → ℕ)
    (hq : ∀ k p,wordQueries (words k p) ≤ quse k)
    (hs : ∀ k p,(pathCharge (P k) p).2 ≤ s k)
    (hc : ∀ k (hk : 1 ≤ k),precisionPromise (W k) (2^k) (precision_two_pow k hk)
      (R k) (encode k) (normal k) (P k) (words k) (φ k) (r0 k))
    (C : ℝ) (d K : ℕ)
    (hpoly : ∀ k,K ≤ k → ((queryDepth (P k)+quse k+s k : ℕ) : ℝ) ≤ C*(k : ℝ)^d) : False := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.no_polynomial_point_constructor W R encode normal hnormal P words φ r0 quse s hq hs hc C d K hpoly

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precision_geometry`; all original parameters and hypotheses are retained. -/
theorem contract_PointSupportPrecisionLower_precision_geometry (t : ℕ) (ht : 2 ≤ t) (w : Fin (precisionMarks t)) (k : Fin t) :
    Metric.closedBall (0 : ℂ) 1 ⊆ Qatlib.Foundations.OpCalculus.ContourCalc.matrixNumericalRange (target w (spikePoint t (precisionTau t) k)) ∧
    Qatlib.Foundations.OpCalculus.ContourCalc.matrixNumericalRange (target w (spikePoint t (precisionTau t) k)) ⊆ Metric.closedBall (0 : ℂ) (3/2) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precision_geometry t ht w k

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.point_literal_block_output_budget`; all original parameters and hypotheses are retained. -/
theorem contract_SupportAnswerTransport_point_literal_block_output_budget (W : Type) [Fintype W] [DecidableEq W]
    (H : ℕ) (hH : 0<H) (N : ℕ) (hN : 0<N) (τ : ℝ) (hτ : 0<τ) (hτ1 : τ ≤ 1/4)
    (R : ℕ) (encode : ℝ → ℝ → Fin R)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W N) R)
    (words : Path P → List (OutputGate (queryDim W N)))
    (φ : Path P → System N → Fin (queryDim W N)) (r0 : Fin (queryDim W N))
    (n : ℕ) (hn : 0<n) (hbudget : 16/τ^2 ≤ (n : ℝ)) (quse s : ℕ)
    (hq : ∀ p,wordQueries (words p) ≤ quse) (hs : ∀ p,(pathCharge P p).2 ≤ s)
    (hbase : constructorPromise (finiteBaseline W N) (finiteBaseline_unitary W N hN)
      (pointAnswer encode normal (⟨0,hN⟩ : Fin N) 0)
      P words φ (literalOutput (⟨0,hN⟩ : Fin N) 0) τ r0)
    (hhidden : ∀ h : Fin H × Fin N,constructorPromise (familyOracle W τ h)
      (familyOracle_unitary W τ hτ.le hτ1 h)
      (pointAnswer encode normal h.2 (spikePoint H τ h.1))
      P words φ (literalOutput h.2 (spikePoint H τ h.1)) τ r0) :
    1/3 ≤ 4*((1001*(queryDepth P+n*quse) : ℕ) : ℝ)/Real.sqrt N+
      ((1001*s : ℕ) : ℝ)*(5*Real.sqrt τ+1/(H : ℝ)) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.point_literal_block_output_budget W H hH N hN τ hτ hτ1 R encode normal hnormal P words φ r0 n hn hbudget quse s hq hs hbase hhidden

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.label_expected_precision_cost_lower`; all original parameters and hypotheses are retained. -/
theorem contract_ExpectedSupportBudgetLower_label_expected_precision_cost_lower (W : Type) [Fintype W] [DecidableEq W]
    (t : ℕ) (ht : 2 ≤ t) (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W (precisionMarks t)) (t+1))
    (words : Path P → List (OutputGate (queryDim W (precisionMarks t))))
    (φ : Path P → System (precisionMarks t) → Fin (queryDim W (precisionMarks t)))
    (r0 : Fin (queryDim W (precisionMarks t))) (B : ℝ)
    (hbase : constructorPromise (finiteBaseline W (precisionMarks t))
      (finiteBaseline_unitary W (precisionMarks t) (precisionMarks_pos t ht)) (fun _ => 0)
      P words φ (literalOutput (⟨0,precisionMarks_pos t ht⟩ : Fin (precisionMarks t)) 0) (precisionTau t) r0)
    (hhidden : ∀ h : Fin t × Fin (precisionMarks t),constructorPromise (familyOracle W (precisionTau t) h)
      (familyOracle_unitary W (precisionTau t) (precision_budget t ht).1.le (precision_budget t ht).2.1 h)
      (labelResponse (precisionTau t) normal h) P words φ
      (literalOutput h.2 (spikePoint t (precisionTau t) h.1)) (precisionTau t) r0)
    (hcost0 : expectedCost (fun mode => unitaryChannel (finiteBaseline W (precisionMarks t) mode)
      (finiteBaseline_unitary W (precisionMarks t) (precisionMarks_pos t ht) mode)) (fun _ => 0) r0 P
      (fun p => wordQueries (words p)) ≤ B)
    (hcosth : ∀ h : Fin t × Fin (precisionMarks t),expectedCost
      (fun mode => unitaryChannel (familyOracle W (precisionTau t) h mode)
        (familyOracle_unitary W (precisionTau t) (precision_budget t ht).1.le (precision_budget t ht).2.1 h mode))
      (labelResponse (precisionTau t) normal h) r0 P (fun p => wordQueries (words p)) ≤ B) :
    (t : ℝ)/192192 ≤ ((3*Nat.ceil (24*B) : ℕ) : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.label_expected_precision_cost_lower W t ht normal hnormal P words φ r0 B hbase hhidden hcost0 hcosth

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.point_expected_precision_cost_lower`; all original parameters and hypotheses are retained. -/
theorem contract_ExpectedSupportBudgetLower_point_expected_precision_cost_lower (W : Type) [Fintype W] [DecidableEq W]
    (t : ℕ) (ht : 2 ≤ t) (R : ℕ) (encode : ℝ → ℝ → Fin R)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W (precisionMarks t)) R)
    (words : Path P → List (OutputGate (queryDim W (precisionMarks t))))
    (φ : Path P → System (precisionMarks t) → Fin (queryDim W (precisionMarks t)))
    (r0 : Fin (queryDim W (precisionMarks t))) (B : ℝ)
    (hc : precisionPromise W t ht R encode normal P words φ r0)
    (hcost : precisionExpectedBound W t ht R encode normal P (fun p => wordQueries (words p)) r0 B) :
    (t : ℝ)/192192 ≤ ((3*Nat.ceil (24*B) : ℕ) : ℝ) := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.point_expected_precision_cost_lower W t ht R encode normal hnormal P words φ r0 B hc hcost

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precisionExpectedBound_nonneg`; all original parameters and hypotheses are retained. -/
theorem contract_ExpectedSupportBudgetLower_precisionExpectedBound_nonneg (W : Type) [Fintype W] [DecidableEq W]
    (t : ℕ) (ht : 2 ≤ t) (R : ℕ) (encode : ℝ → ℝ → Fin R) (normal : ℝ → ℂ)
    (P : Program (queryDim W (precisionMarks t)) R) (use : Path P → ℕ)
    (r0 : Fin (queryDim W (precisionMarks t))) (B : ℝ)
    (hcost : precisionExpectedBound W t ht R encode normal P use r0 B) : 0 ≤ B := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precisionExpectedBound_nonneg W t ht R encode normal P use r0 B hcost

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.precisionExpectedBound_mono`; all original parameters and hypotheses are retained. -/
theorem contract_ExpectedSupportBudgetLower_precisionExpectedBound_mono (W : Type) [Fintype W] [DecidableEq W]
    (t : ℕ) (ht : 2 ≤ t) (R : ℕ) (encode : ℝ → ℝ → Fin R) (normal : ℝ → ℂ)
    (P : Program (queryDim W (precisionMarks t)) R) (use use' : Path P → ℕ)
    (r0 : Fin (queryDim W (precisionMarks t))) (B : ℝ)
    (hle : ∀ p,use p ≤ use' p)
    (hcost : precisionExpectedBound W t ht R encode normal P use' r0 B) :
    precisionExpectedBound W t ht R encode normal P use r0 B := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.precisionExpectedBound_mono W t ht R encode normal P use use' r0 B hle hcost

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.source_expected_precision_cost_lower`; all original parameters and hypotheses are retained. -/
theorem contract_ExpectedSupportBudgetLower_source_expected_precision_cost_lower (W : Type) [Fintype W] [DecidableEq W]
    (t : ℕ) (ht : 2 ≤ t) (R : ℕ) (encode : ℝ → ℝ → Fin R)
    (normal : ℝ → ℂ) (hnormal : ∀ a,‖normal a‖=1)
    (P : Program (queryDim W (precisionMarks t)) R)
    (cs : Path P → List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Fin (queryDim W (precisionMarks t)))))
    (L Rf : Path P → Matrix (Fin (queryDim W (precisionMarks t))) (System (precisionMarks t)) ℂ)
    (r0 : Fin (queryDim W (precisionMarks t))) (B : ℝ)
    (hc : sourcePrecisionPromise W t ht R encode normal P cs L Rf r0)
    (hcost : precisionExpectedBound W t ht R encode normal P
      (fun p => Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (cs p)) r0 B) :
    (t : ℝ)/192192 ≤ 72*B+3 := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.source_expected_precision_cost_lower W t ht R encode normal hnormal P cs L Rf r0 B hc hcost

/-- Complete fixed-source statement for `QuantumAlgorithm.OpenQuestions.NonnormalMatrixFunctions.BlockSampling.no_polynomial_expected_source_constructor`; all original parameters and hypotheses are retained. -/
theorem contract_ExpectedSupportBudgetLower_no_polynomial_expected_source_constructor (W : ℕ → Type)
    [∀ k,Fintype (W k)] [∀ k,DecidableEq (W k)]
    (normal : ℕ → ℝ → ℂ) (hnormal : ∀ k a,‖normal k a‖=1)
    (P : ∀ k,Program (queryDim (W k) (precisionMarks (2^k))) (2^(2*k+10)))
    (cs : ∀ k,Path (P k) → List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Fin (queryDim (W k) (precisionMarks (2^k))))))
    (L Rf : ∀ k,Path (P k) → Matrix (Fin (queryDim (W k) (precisionMarks (2^k)))) (System (precisionMarks (2^k))) ℂ)
    (r0 : ∀ k,Fin (queryDim (W k) (precisionMarks (2^k)))) (B : ℕ → ℝ)
    (hc : ∀ k (hk : 1 ≤ k),sourcePrecisionPromise (W k) (2^k) (precision_two_pow k hk)
      (2^(2*k+10)) (supportBits (2*k+7)) (normal k) (P k) (cs k) (L k) (Rf k) (r0 k))
    (hcost : ∀ k (hk : 1 ≤ k),precisionExpectedBound (W k) (2^k) (precision_two_pow k hk)
      (2^(2*k+10)) (supportBits (2*k+7)) (normal k) (P k)
      (fun p => Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (cs k p)) (r0 k) (B k))
    (C : ℝ) (d K : ℕ) (hpoly : ∀ k,K ≤ k → B k ≤ C*(k : ℝ)^d) : False := by
  exact Qatlib.Papers.CrouzeixLS26.AccessLower.BlockSampling.no_polynomial_expected_source_constructor W normal hnormal P cs L Rf r0 B hc hcost C d K hpoly

end QatlibTests.OQAccessLower4
