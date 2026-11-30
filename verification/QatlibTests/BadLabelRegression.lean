/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.BadLabelMixtureBound
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for the Bad-Label Mixture Bound

Re-proves the bad-label mixture bound on concrete finite distributions: the trace distance between averaged state families is bounded by the mass of the labels where they differ, both directly and after a positive trace-preserving map measured through a finite POVM.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.MixedFidelity.TraceNormRankBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
namespace QatlibTests.BadLabelRegression
open Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound Matrix Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open scoped BigOperators Classical
example (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 7)) (rho sigma : Fin 7 → Qatlib.Foundations.PureStateMath.DensityOperator 2)
    (bad : Finset (Fin 7)) (hg : ∀ x,x∉bad → rho x=sigma x) :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p rho-Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p sigma)/2≤∑x∈bad,p.prob x :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.trace_distance_le_bad_mass p rho sigma bad hg
example (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 7)) (rho : Fin 7 → Qatlib.Foundations.PureStateMath.DensityOperator 2) :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p rho-Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p rho)/2≤0 := by simp
example (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 7)) (rho sigma : Fin 7 → Qatlib.Foundations.PureStateMath.DensityOperator 2) :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p rho-Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p sigma)/2≤1 := by
  simpa only [p.sum_one] using Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.trace_distance_le_bad_mass p rho sigma Finset.univ
    (fun x hx => False.elim (hx (Finset.mem_univ x)))
example (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 7)) (rho sigma : Fin 7 → Qatlib.Foundations.PureStateMath.DensityOperator 2)
    (bad : Finset (Fin 7)) (hg : ∀ x,x∉bad → rho x=sigma x)
    (E : Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.FinitePOVM (Fin 5) 3) (T : MatrixMap (Fin 2) (Fin 3) ℂ)
    (hT : T.IsPositive) (ht : T.IsTracePreserving) :
    let hr : Qatlib.Foundations.PureStateMath.IsDensityOperator (T (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p rho)) :=
      ⟨hT (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average_density p rho).1,(ht _).trans (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average_density p rho).2⟩
    let hs : Qatlib.Foundations.PureStateMath.IsDensityOperator (T (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p sigma)) :=
      ⟨hT (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average_density p sigma).1,(ht _).trans (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average_density p sigma).2⟩
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability.advantage (Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.povmRecordLaw E (T (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p rho)) hr)
      (Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.povmRecordLaw E (T (Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.average p sigma)) hs)≤∑x∈bad,p.prob x :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.BadLabelMixtureBound.measured_after_channel p rho sigma bad hg E T hT ht
end QatlibTests.BadLabelRegression
