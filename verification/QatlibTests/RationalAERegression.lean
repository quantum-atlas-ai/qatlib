/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.NormNum.NatLog
public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Rational Multi-Source Estimation

Instantiates the rational multi-source amplitude-estimation interface on a concrete grid fixture, consuming its instruction sequence, decoded output, resource ledger, and success-event identities without supplying an answer or cost certificate as an assumption.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
namespace QatlibTests.RationalAERegression
open Matrix Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation
open scoped Classical BigOperators

/-- The exact `grid_fixture` invariant under the original hypotheses and resource conventions. -/
private theorem grid_fixture : Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid 1 1 (1/8)=256 := by
  have hc := Nat.clog_pow 2 16 (by decide)
  norm_num only [show (2:ℕ)^16=65536 from by decide] at hc
  norm_num [Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits,
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.requestBits,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.request,
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.dyadicBits,hc]

example : Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid 1 1 (1/8)=256 := grid_fixture
example : Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits 1 (1/8)=6 := by norm_num [Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.requestBits,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.request,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.dyadicBits]
example : Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid 0 0 0=2 := by norm_num [Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counterBits,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.requestBits,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.decoderBits,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.request,Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.dyadicBits]
example (T B eps : ℚ) (hT : 0≤T) (hB : 0≤B) :
    (Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T B eps : ℚ)^2 ≤ 8+4*Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.request T B eps :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.counter_square_upper T B eps hT hB
example (T B eps : ℚ) (hT : 0<T) (heps : 0<eps)
    (O : Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.Source → Matrix Bool Bool ℂ)
    (A : List (Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.Step Bool)) (S : Finset Bool)
    (hO : ∀ s, O s∈Matrix.unitaryGroup Bool ℂ) (hA : Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.WellFormed A)
    (hb : (T:ℝ)*Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.amplitude O A false S≤(B:ℝ)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.output T B eps O A false S)
      (Finset.univ.filter (fun z =>
        |(Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.decode T B eps z.1:ℝ)-
          (T:ℝ)*Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.amplitude O A false S|≤5*(eps:ℝ)/8))≥8/Real.pi^2 :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.success_actual_mass T B eps hT heps O A false S hO hA hb

example (T B eps : ℚ) (hT : 0<T) (heps : 0<eps)
    (O : Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.Source → Matrix Bool Bool ℂ)
    (A : List (Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.Step Bool)) (S : Finset Bool)
    (hO : ∀ s, O s∈Matrix.unitaryGroup Bool ℂ) (hA : Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.WellFormed A)
    (hb : (T:ℝ)*Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.amplitude O A false S≤(B:ℝ))
    (mu : ℝ) (hbiased : |(T:ℝ)*Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.amplitude O A false S-mu|≤(eps:ℝ)/4) :
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.output T B eps O A false S)
      (Finset.univ.filter (fun z => |(Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.decode T B eps z.1:ℝ)-mu|≤7*(eps:ℝ)/8))≥8/Real.pi^2 :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.success_to_center T B eps hT heps O A false S hO hA hb mu hbiased

example (A : List (Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.Step Bool)) (hA : Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.WellFormed A)
    (s : Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.Source) :
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.queryCount s (Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.instructions 1 1 (1/8) A false ∅)=
      511*Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.queryCount s A := by
  have h := (Qatlib.Concepts.AmplitudeCore.PreparedReadout.RationalMultiSourceAE.resources 1 1 (1/8) A false ∅ hA).2.1 s
  have hg : Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid 1 1 (1/8)=256 := grid_fixture
  simpa only [hg] using h
end QatlibTests.RationalAERegression
