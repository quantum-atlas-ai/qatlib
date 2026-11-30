/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover
public import Qatlib.Concepts.ShadowModels.UStatBackend.ReceivedStatistics.GroupedPairStatistics
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.BinaryBayesTable
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.FourierLabelHelpers.NativeAuxiliary
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Regression Checks for Extracted Public Statements

Re-proves a cross-section of extracted public statements as examples: the controlled semantics of token-preserving Grover iterations, gate counts for empty preparations, the rank-one trace-norm identity, cross terms of grouped pair statistics, and Bayes-table consumers over arbitrary finite observation types.
-/
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.MixedFidelity.TraceNormRankBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

set_option autoImplicit false
namespace QatlibTests.OQPublicExtractionRegression
open scoped BigOperators
open Matrix

/-- The controlled semantics of the full unknown-source word, preserving the
real source and all previous work bits. -/
example {H : Type} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (word : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep H))
    (seed : H) (S : Finset H) (hU : U ∈ unitaryGroup H ℂ)
    (hw : Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate (Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := Bool) U)
      (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.instructions word seed S) =
        Qatlib.Concepts.LocalMachine.LocalTransport.controlOracle (Qatlib.Concepts.LchsSimulation.StaticLchs.preparedAAIterate (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate U word) seed S) :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.evaluate_instructions U word seed S hU hw

/-- An empty preparation still emits the two known reflections, none of them
omitted from the count. -/
example (seed : Fin 1) (S : Finset (Fin 1)) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.instructions [] seed S) = 0 ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.instructions [] seed S) = 2 := by
  simpa only [Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount, Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount, mul_zero, zero_add]
    using Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover.counts [] seed S

/-- Arbitrary complex amplitudes, the zero vector, and the empty index all lie
within the public identity. -/
example {I : Type*} [Fintype I] [DecidableEq I] (u v : I → ℂ) :
    (Matrix.vecMulVec u (star v)).traceNorm =
      Real.sqrt ((∑ i, Complex.normSq (u i)) * (∑ i, Complex.normSq (v i))) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_rankOne_eq u v

example (u v : Fin 0 → ℂ) : (Matrix.vecMulVec u (star v)).traceNorm = 0 := by
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_rankOne_eq]
  simp

/-- Two independent records carrying the same label still produce a cross
term; records may not be deduplicated by value. -/
example : (∑ x : Fin 1,
    ((Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSum (fun _ : Fin 2 => (0 : Fin 1))
      (fun _ => (1 : ℝ)) x)^2 -
    Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSquares (fun _ : Fin 2 => (0 : Fin 1))
      (fun _ => (1 : ℝ)) x)) = 2 := by
  norm_num [Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSum,
    Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSquares, Fin.sum_univ_two]

/-- Real-valued observations are not restricted to ±1; the diagonal must
subtract squares rather than counts. -/
example : (∑ x : Fin 1,
    ((Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSum (fun _ : Fin 2 => (0 : Fin 1))
      ![(3 : ℝ),4] x)^2 -
    Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSquares (fun _ : Fin 2 => (0 : Fin 1))
      ![(3 : ℝ),4] x)) = 24 := by
  norm_num [Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSum,
    Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSquares, Fin.sum_univ_two]

example {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
    (J : I → S) (z : I → ℝ) (τ : S → S) (hz : ∀ i, (z i)^2=1) :
    (∑ x : S, (Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSum J z x *
      Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordSum J z (τ x) -
      if τ x=x then Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.groupedRecordCount J x else 0)) =
      ∑ i : I, ∑ j : I, if i ≠ j ∧ J j=τ (J i) then z i*z j else 0 :=
  Qatlib.Concepts.ShadowModels.UStatBackend.GroupedPairStatistics.spin_streaming_numerator J z τ hz

/-- The public Bayes table now consumes an arbitrary finite observation type
rather than a fixed two-bit type. -/
example {X : Type*} [Fintype X] (P Q : X → Bool → ℝ) :
    |Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.accTab P - Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.accTab Q| ≤
      ∑ x : X, (|P x false-Q x false|+|P x true-Q x true|) :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.accTab_lipschitz P Q

example (P Q : Fin 0 → Bool → ℝ) :
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.accTab P = Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.accTab Q := by
  simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.accTab]

/-- The consumer of the paper's averaged bound does not supply the target
output distance as a hypothesis of the conclusion. -/
example {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hone : ∑ x, p x=1)
    (ρ σ : X → Matrix I I ℂ) (R : ℝ)
    (hR : ∀ x, (ρ x-σ x).traceNorm/2 ≤ R) :
    ((∑ x, (p x : ℂ) • ρ x)-(∑ x, (p x : ℂ) • σ x)).traceNorm/2 ≤ R :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.FourierLabelHelpers.lemma_three_three_distance_bound p hp hone ρ σ R hR

end QatlibTests.OQPublicExtractionRegression
