/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MixedFidelity.FidelityMetric.FourierLabelHelpers.NativeFiniteOutput
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.InstrumentPureDistance
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.Transport
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.FinitePOVMTraceDistance
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Finite-Output Trace Distance

Consumes trace-distance helpers on concrete instruments and outputs: finite POVM record laws with their distinguishability, instrument-to-pure-state distances, and the complex arrow trace-norm transport.
-/
set_option autoImplicit false
open Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace (instrumentProb)
set_option warningAsError true
namespace QatlibTests.TraceDistanceRegression
open Matrix Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open scoped BigOperators
example : Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow 0 0 Complex.I) = 2 := by
  rw [Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.arrow_traceNorm]
  norm_num
-- n=0 retains no scalar tail; n=3 contributes three actual singular values.
example : Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 3 0 0 1 0) / 2 = 3/2 := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 3 0 0 1 1 0 (by norm_num)
  simpa using h
example (ell mass tail : ℝ) (z : ℂ) :
    Matrix.traceNorm (Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.fullBlock 0 ell mass tail z)/2 =
      max |mass| (Real.sqrt ((2*ell+mass)^2+4*‖z‖^2))/2 := by
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.normalized_fullBlock_half_traceNorm 0 ell mass tail 1 z (by norm_num)
  simpa using h
example {O : Type} [Fintype O] [DecidableEq O] (I : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument O 2 3)
    (psi phi : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hp : Qatlib.Foundations.PureStateMath.Normalized psi) (hq : Qatlib.Foundations.PureStateMath.Normalized phi) :
    (1/2 : ℝ)*(∑ o, |instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct psi) o-Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (Qatlib.Foundations.PureStateMath.Reflection.outerProduct phi) o|) ≤
      Real.sqrt (1-‖Qatlib.Foundations.PureStateMath.Inner psi phi‖^2) :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.instrument_pure_tv_le_sqrt_fidelity I psi phi hp hq
example (E : Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.FinitePOVM (Fin 7) 2) (A B : Qatlib.Foundations.PureStateMath.Operator 2)
    (hA : Qatlib.Foundations.PureStateMath.IsDensityOperator A) (hB : Qatlib.Foundations.PureStateMath.IsDensityOperator B) :
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability.advantage (Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.povmRecordLaw E A hA) (Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.povmRecordLaw E B hB) ≤
      Matrix.traceNorm (A-B)/2 := Qatlib.Concepts.MixedFidelity.FidelityMetric.FinitePOVMTraceDistance.measured_advantage_le E A B hA hB
example (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 7)) :
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability.advantage p q = Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteInformationDivergence.tv p q :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability.advantage_eq_tv p q
example (E : Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.FinitePOVM (Fin 7) 3) (T : MatrixMap (Fin 2) (Fin 3) ℂ)
    (hT : T.IsPositive) (ht : T.IsTracePreserving) (rho sigma : Qatlib.Foundations.PureStateMath.DensityOperator 2) :
    let hr : Qatlib.Foundations.PureStateMath.IsDensityOperator (T rho.val) := ⟨hT rho.property.1,(ht rho.val).trans rho.property.2⟩
    let hs : Qatlib.Foundations.PureStateMath.IsDensityOperator (T sigma.val) := ⟨hT sigma.property.1,(ht sigma.val).trans sigma.property.2⟩
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability.advantage (Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.povmRecordLaw E (T rho.val) hr)
      (Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt.povmRecordLaw E (T sigma.val) hs) ≤ Matrix.traceNorm (rho.val-sigma.val)/2 :=
  Qatlib.Concepts.MixedFidelity.FidelityMetric.FourierLabelHelpers.native_finite_output_data_processing E T hT ht rho sigma
end QatlibTests.TraceDistanceRegression
