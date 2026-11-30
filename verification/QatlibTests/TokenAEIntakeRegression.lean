/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation
public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanSubstitution

@[expose] public section


/-!
# Regression Checks for Token-Preserving Amplitude Estimation

Checks the token-preserving amplitude-estimation intake: a preparation containing one source query costs seven source calls at grid size four rather than a free known matrix, and the new clean bit is recovered from full unitarity, not just the compressed angle.
-/
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

set_option autoImplicit false
open Qatlib.Concepts.AmplitudeCore.PreparedReadout (aeEstimate)
namespace QatlibTests.TokenAEIntakeRegression
open Matrix
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation
open scoped BigOperators

example {H : Type} [Fintype H] [DecidableEq H] (M : ℕ) (hM : 0<M)
    (word : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep H)) (seed : H) (S : Finset H)
    (hw : Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word) :
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.instructions M word seed S) ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.instructions M word seed S) = (2*M-1)*Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount word ∧
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.instructions M word seed S) =
        (2*M-1)*Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word + 4*(M-1)+2 :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.resources M hM word seed S hw

/-- A preparation genuinely containing one source query costs 7 source calls at M=4, not collapsed into a free known matrix. -/
example : Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.instructions 4 ([.forward] : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Fin 2))) 0 ∅)=7 := by
  have h := Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.resources 4 (by decide) ([.forward] : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Fin 2))) 0 ∅ (by simp)
  simpa [Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount] using h.2.1

/-- M=1 keeps the genuine preparation but still emits two Fourier matrix macros. -/
example : Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.instructions 1 ([] : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Fin 1))) 0 ∅)=2 := by
  have h := Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.resources 1 (by decide) ([] : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Fin 1))) 0 ∅ (by simp)
  simpa [Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount] using h.2.2

/-- The target is the mass of the same genuine query preparation; the success probability is not supplied externally and no workspace bits are deleted. -/
example {H : Type} [Fintype H] [DecidableEq H]
    (M : ℕ) (hM : 2 ≤ M) (U : Matrix H H ℂ) (word : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep H))
    (seed : H) (S : Finset H) (hU : U ∈ unitaryGroup H ℂ)
    (hw : Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word) :
    let p := Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate U word *ᵥ Qatlib.Foundations.PureStateMath.Ket seed) S
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.output M (by omega) U word seed S)
      (Finset.univ.filter (fun z : Fin M × (Bool × H) =>
        |aeEstimate M z.1-p| ≤ 2*Real.pi*Real.sqrt (p*(1-p))/(M : ℝ)+
          Real.pi^2/(M : ℝ)^2)) ≥ 8/Real.pi^2 :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.bhmt_actual M hM U word seed S hU hw

/-- The inversion of the new clean bit comes from full unitarity, not just from the compressed angle. -/
example {H : Type} [Fintype H] [DecidableEq H]
    (W : Matrix (Bool × H) (Bool × H) ℂ)
    (body : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Bool × H))) (word : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep H))
    (hbody : Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit body) (hw : Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word) :
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.instructions body word)) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.instructions body word)) =
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount body * Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount word ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.instructions body word)) =
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word+Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount body*Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount word :=
  Qatlib.Concepts.AmplitudeCore.PreparedReadout.CleanOracleSubstitution.inverse_resources W body word hbody hw

end QatlibTests.TokenAEIntakeRegression
