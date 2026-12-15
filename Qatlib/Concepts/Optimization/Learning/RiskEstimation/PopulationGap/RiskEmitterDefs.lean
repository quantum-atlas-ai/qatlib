/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.AmplitudeReadoutDefs
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.NativeRiskDefs
public import Qatlib.Concepts.Execution.Precision.NativeNumerics.EmpiricalRisk.EmpiricalRiskConsumers
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.VaRQuantile.BisectFiniteRoutingSubgoalQuan
public import Qatlib.Concepts.Operator.Norms.PhaseGeometry.RationalCayleyPhase
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.Implementation
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.ImplementationDefs
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.GatesDefs
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.OrderShorDefs
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.FiniteBitAccessDefs
public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PopulationGap.FiniteBitLedgerDefs

@[expose] public section

/-!
# Signed threshold emitter records

This module records signed dyadic threshold loading, its integer numerator and greatest common
divisor reduction, and the resulting rational readout decision. `riskEmitter` packages this data
for threshold comparisons in the quantum risk setting of [WoernerEgger2019].

The decision theorems prove that acceptance is sound for the original real threshold. Rejection
of a readout that still lies below the real threshold can occur only within the dyadic loading
error window.

## Main statements

* `riskEmitter_threshold_error`: strict dyadic loading error.
* `riskEmitter_decision_sound`: acceptance implies the original threshold comparison.
* `riskEmitter_decision_window`: localization of rejected values below the real threshold.

## References

* [Woerner and Egger, 2019][WoernerEgger2019]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.LinearLearning.ConcisePipeline

open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.PeriodSampling.FactorAlgorithm

open Qatlib
open Matrix
open scoped ENNReal Classical BigOperators
open Qatlib
open Qatlib.Concepts.RiskEstimation.CDFEstimation
open Qatlib.Concepts.RiskEstimation.CVaREstimation
open Qatlib
open Qatlib.Concepts.RiskEstimation.PopulationGap
open Qatlib.Concepts.RiskEstimation.VaRQuantile
open Qatlib.Concepts.RiskEstimation.VaRQuantile.Papers.QuantumRiskAnalysis2018
open Qatlib
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I] [DecidableEq I]
variable {n N : ℕ}

namespace Qatlib.Concepts.RiskEstimation.PopulationGap
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.RiskEstimation.PopulationGap (clause11 euclid_gcd_fuel)
open Qatlib.Concepts.RiskEstimation.PopulationGap (shorBitLength euclidGcd euclidStepBound)
open Qatlib.Concepts.RiskEstimation.PopulationGap (SpaceSchedule)

/-- A rational threshold, its integer numerator, a natural reduction factor, and a Boolean
comparison decision. -/
structure RiskEmitterRecord where

  threshold : ℚ

  numerator : ℤ

  reduction : ℕ

  decision : Bool

/-- Packages the loaded threshold and numerator, their greatest common divisor with `2 ^ k`, and
the decision whether the readout is at most the loaded threshold. -/
noncomputable def riskEmitter (k : ℕ) (t : ℝ) (readout : ℚ) : RiskEmitterRecord where
  threshold := loadReal k t
  numerator := loadNumerator k t
  reduction := Nat.gcd (loadNumerator k t).natAbs (2 ^ k)
  decision := decide (readout ≤ loadReal k t)

/-- The emitter's threshold field equals `loadReal k t`. -/
theorem riskEmitter_threshold (k : ℕ) (t : ℝ) (readout : ℚ) :
    (riskEmitter k t readout).threshold = loadReal k t := rfl

/-- The emitter's threshold differs from the real threshold by strictly less than `(1 / 2) ^ k`. -/
theorem riskEmitter_threshold_error (k : ℕ) (t : ℝ) (readout : ℚ) :
    |((riskEmitter k t readout).threshold : ℝ) - t| < (1/2 : ℝ)^k := by
  rw [riskEmitter_threshold]
  exact loadReal_error k t

/-- The emitter's reduction field at zero readout is the greatest common divisor of the absolute
loaded numerator and `2 ^ k`. -/
theorem riskEmitter_reduction (k : ℕ) {t : ℝ} :
    (riskEmitter k t 0).reduction = Nat.gcd ((loadNumerator k t).natAbs) (2 ^ k) := rfl

/-- The emitter's decision is exactly the Boolean comparison of the readout with the loaded
threshold. -/
theorem riskEmitter_decision (k : ℕ) (t : ℝ) (readout : ℚ) :
    (riskEmitter k t readout).decision = decide (readout ≤ loadReal k t) := rfl

/-- A readout at most the loaded threshold is accepted by the emitter. -/
theorem riskEmitter_decision_of_le_load (k : ℕ) {t : ℝ} (readout : ℚ)
    (hreadout : (readout : ℝ) ≤ (loadReal k t : ℝ)) :
    (riskEmitter k t readout).decision = true := by
  rw [riskEmitter_decision]
  have hq : readout ≤ loadReal k t := (rat_le_iff _ _).mpr hreadout
  simp [hq]

/-- An accepted readout is at most the original real threshold. -/
theorem riskEmitter_decision_sound (k : ℕ) {t : ℝ} (readout : ℚ)
    (hdec : (riskEmitter k t readout).decision = true) :
    (readout : ℝ) ≤ t := by
  rw [riskEmitter_decision] at hdec
  have hq : readout ≤ loadReal k t := by
    by_contra hc
    simp [hc] at hdec
  have hle : (loadReal k t : ℝ) ≤ t := loadReal_le k t
  have hq' : (readout : ℝ) ≤ (loadReal k t : ℝ) := (rat_le_iff _ _).mp hq
  exact le_trans hq' hle

/-- A readout strictly above the original real threshold is rejected. -/
theorem riskEmitter_decision_of_gt (k : ℕ) {t : ℝ} (readout : ℚ)
    (hreadout : (readout : ℝ) > t) :
    (riskEmitter k t readout).decision = false := by
  rw [riskEmitter_decision]
  have hq : ¬ readout ≤ loadReal k t := by
    intro hc
    have hc' : (readout : ℝ) ≤ (loadReal k t : ℝ) := (rat_le_iff _ _).mp hc
    exact (not_le_of_gt hreadout) (le_trans hc' (loadReal_le k t))
  simp [hq]

/-- A rejected readout at most the original threshold lies strictly above the loaded threshold
and less than `(1 / 2) ^ k` above it. -/
theorem riskEmitter_decision_window (k : ℕ) {t : ℝ} (readout : ℚ)
    (hdec : (riskEmitter k t readout).decision = false)
    (hreadout : (readout : ℝ) ≤ t) :
    (loadReal k t : ℝ) < (readout : ℝ) ∧ (readout : ℝ) - (loadReal k t : ℝ) < (1/2 : ℝ)^k := by
  rw [riskEmitter_decision] at hdec
  have hq : ¬ readout ≤ loadReal k t := by
    by_contra hc
    simp [hc] at hdec
  have hle : (loadReal k t : ℝ) ≤ t := loadReal_le k t
  have herr : |((loadReal k t : ℝ) - t)| < (1/2 : ℝ)^k := loadReal_error k t
  have hq' : (loadReal k t : ℝ) < (readout : ℝ) :=
    lt_of_not_ge ((rat_le_iff _ _).not.mp hq)
  have habs : |((loadReal k t : ℝ) - t)| = t - (loadReal k t : ℝ) := by
    have h1 : (loadReal k t : ℝ) - t ≤ 0 := by linarith
    rw [abs_of_nonpos h1]
    ring
  constructor
  · exact hq'
  · linarith
end Qatlib.Concepts.RiskEstimation.PopulationGap
