/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.DirectThermalHistory
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

open Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.MixedFidelity.TraceNormRankBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
/-! A standalone regression consumer of the original positive-temperature finite-gate construction, adapted to arbitrary report functions.
It uses the actual 28-bit word and takes no known-output-error hypothesis; the path-grouping shortcut is not imported. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.ThermalHistoryIntakeRegression
open Matrix Qatlib.Papers.ThermalDrift26.ThermalSampling Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits
open scoped BigOperators ComplexOrder
/-- The exact `c_bounds` invariant under the original hypotheses and resource conventions. -/
private theorem c_bounds :
    (127/128 : ℝ) ≤ Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (1/8) ∧ Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (1/8) ≤ 8129/8192 := by
  have hn := Qatlib.Papers.ThermalDrift26.ThermalSampling.direct_rotation_normalized (1/8)
  have hc : (0 : ℝ) ≤ Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (1/8) := by unfold Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos; positivity
  have hsq : 65 * Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (1/8)^2 = 64 := by
    dsimp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin] at hn
    nlinarith
  constructor
  · by_contra h
    have he := mul_self_le_mul_self hc (le_of_lt (lt_of_not_ge h))
    nlinarith
  · by_contra h
    have he := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 8129/8192)
      (le_of_lt (lt_of_not_ge h))
    nlinarith

/-- The exact `actual_positive_word_error` invariant under the original hypotheses and resource conventions. -/
private theorem actual_positive_word_error :
    Qatlib.Papers.ThermalDrift26.ThermalSampling.cleanWordErrorSq 27 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8128 1016 3620) (1/8) ≤ (1/2048 : ℝ)^2 := by
  apply Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_hclean 14 12 8128 1016 3620 (by decide) (by decide)
    (1/8) (1/8192) (1/2048) (by norm_num)
  · norm_num [Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalDyadicCoefficient]
    linarith [c_bounds.1]
  · norm_num [Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalDyadicCoefficient, Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin]
    linarith [c_bounds.1]
  · norm_num [Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalDyadicCoefficient]
    linarith [c_bounds.2]
  · norm_num [Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalDyadicCoefficient, Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin]
    linarith [c_bounds.2]
  · norm_num

-- This angle is a finite positive physical source parameter, not a=1
-- or a replacement of the real exponential by a dyadic target.
example : Real.tanh (Real.log (9/7) / 2) = (1/8 : ℝ) := by
  have ha := Real.artanh_eq_half_log (x := (1/8 : ℝ)) (by norm_num)
  norm_num at ha
  have ht := Real.tanh_artanh (x := (1/8 : ℝ)) (by norm_num)
  rw [ha] at ht
  convert ht using 1
  congr 1
  ring

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8128 1016 3620)) ≤ 303035 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8128 1016 3620)) = 0 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_cost 14 12 8128 1016 3620 (by decide) (by decide)
  norm_num at h ⊢
  exact h


/-- The same actual finite word is invoked repeatedly, with an arbitrary raw report retained (report collisions are allowed). -/
example {L d N : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d)
    (report : Qatlib.Papers.ThermalDrift26.ThermalSampling.SourceHistory L N → R) :
    (1/2 : ℝ)*Matrix.traceNorm
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.historyReport report (Qatlib.Papers.ThermalDrift26.ThermalSampling.storedSourceRun F p
        (Qatlib.Papers.ThermalDrift26.ThermalSampling.wordPreparationState 27 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8128 1016 3620)
          (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_legal 14 12 8128 1016 3620 (by decide) (by decide))) rho N)-
        Qatlib.Papers.ThermalDrift26.ThermalSampling.historyReport report (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathSourceMatrix F p (1/8) rho N)) ≤ (N : ℝ)/2048 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.storedSourceRun_report_budget F p p (1/8)
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.wordPreparationState 27 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8128 1016 3620)
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_legal 14 12 8128 1016 3620 (by decide) (by decide)))
    rho report (1/2048) 0
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.wordPreparation_error 27 _ _ (1/8) (1/2048) (by norm_num) actual_positive_word_error)
    (by simp)
  simpa only [add_zero, div_eq_mul_inv, one_mul] using h

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L))
    (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) (eta : Qatlib.Foundations.PureStateMath.DensityOperator 2) :
    Qatlib.Papers.ThermalDrift26.ThermalSampling.storedSourceRun F p eta rho 0 = Qatlib.Papers.ThermalDrift26.ThermalSampling.pathSourceMatrix F p (1/8) rho 0 := by
  rw [← Qatlib.Papers.ThermalDrift26.ThermalSampling.storedSourceRun_ideal]
  rfl

end QatlibTests.ThermalHistoryIntakeRegression
