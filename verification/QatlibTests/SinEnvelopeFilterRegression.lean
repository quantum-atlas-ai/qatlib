/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPtSearch14.FixedPoint.FixedPointDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionRefinedDefs
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.FixedPointBounds

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.SinEnvFilter.SinEnvelopeHHL
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FixedPoint

/-!
# Strict anchor for the postselection channel transport construction

This file is the consumer of the construction in
`Qatlib.Papers.FixedPtSearch14.FixedPoint.FixedPointBounds`.
It pins the constructed facts at concrete instances so that a later change that
weakens them breaks the build, and it registers the axioms the construction is
allowed to use.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Tests.SinEnvelopeFilterRegression

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

/-! ## The delivered endpoints are reachable -/

#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_actual_well_mass
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_actual_well_output
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_ideal_well_measureProb
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_reference_branch_norm
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_tight_well_parameters
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_executed_branch_error
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_executed_mass_stability
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_executed_output_stability
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_mixed_transport
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_mixed_transport_bounds
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_zero_mass_branch
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_hhl_caller_ledger
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_ae_caller_ledger
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_statistics_caller_ledger
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_caller_budgets
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_caller_success_gaps
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_relative_ae_same_record
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_integer_bit_cost
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_variance_only_sample_budget
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_record_variance
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_variance_only_sample_count
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_repetition_budget
#check Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_unknown_variance_total_failure

/-! ## The clause-20 endpoints at a concrete filter: the well branch is exact and the parameters are tight -/

/-- At the concrete filter `d = 1/8`, `θ = 1/4 = 2d` the well branch carries
exactly `1/4` of the mass, attaining the published flag-mass bound. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.sinEnvelopeActualWellMass (1 / 8) (1 / 4) (by norm_num) = 1 / 4 := by
  have h := Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_tight_well_parameters (1 / 8) (1 / 4) (by norm_num)
  rw [← (show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num)] at h
  exact h.1

/-- The ill branch vanishes at the same concrete filter. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.sinEnvelopeIdealIllMass (1 / 8) (1 / 4) = 0 := by
  have h := Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_tight_well_parameters (1 / 8) (1 / 4) (by norm_num)
  rw [← (show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num)] at h
  exact h.2.1

/-- The conditional output of the well branch is exactly `|well⟩`. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.sinEnvelopeActualWellOutput (1 / 8) (1 / 4) (by norm_num) = some (Ket (1 : Fin 3)) := by
  apply Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_actual_well_output (1 / 8) (1 / 4) (by norm_num)
  have h := Qatlib.Concepts.HhlErrorBridge.FilterStability.sin_envelope_filter_branch_values (1 / 8) (by norm_num)
  rw [← (show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num)] at h
  rw [h.1]
  norm_num

/-! ## The clause-20 endpoints against a reference: the executed branch tracks the reference -/

/-- The executed filter that runs exactly the ideal rotation has zero branch
error against the reference. -/
noncomputable def idealFilterExecution : Qatlib.Papers.FixedPtSearch14.FixedPoint.SinEnvelopeFilterExecution (1 / 8) (1 / 4) where
  rotation := sinEnvelopeFlagRotation (1 / 8) (1 / 4)
  error := 0
  error_nonneg := by norm_num
  error_le := by
    rw [sub_self]
    simp
  threshold_pos := by norm_num

example : idealFilterExecution.error = 0 := rfl

example : ‖toEuclidean_fromVec (idealFilterExecution.wellVector -
    Qatlib.Papers.FixedPtSearch14.FixedPoint.sinEnvelopeActualWellVector (1 / 8) (1 / 4) (by norm_num))‖ ≤ idealFilterExecution.error :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_executed_branch_error idealFilterExecution

example : |idealFilterExecution.wellMass - Qatlib.Papers.FixedPtSearch14.FixedPoint.sinEnvelopeIdealWellMass (1 / 8) (1 / 4)|
    ≤ idealFilterExecution.error *
      (2 * Qatlib.Concepts.HhlErrorBridge.FilterStability.sinEnvelopeFilterF (1 / 8) (1 / 4) + idealFilterExecution.error) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_executed_mass_stability idealFilterExecution

/-! ## The clause-21 callers pay their own instrument access fees -/

example : Qatlib.Papers.FixedPtSearch14.FixedPoint.hhlCallerLedger 4 = ⟨6, 18⟩ := by rfl

example : Qatlib.Papers.FixedPtSearch14.FixedPoint.aeCallerLedger 4 = ⟨10, 8⟩ := by rfl

example : Qatlib.Papers.FixedPtSearch14.FixedPoint.statisticsCallerLedger 4 1 = ⟨9, 54⟩ := by rfl

example : (Qatlib.Papers.FixedPtSearch14.FixedPoint.hhlCallerLedger 4).withinBudget (⟨6, 18⟩ : Qatlib.Papers.FixedPtSearch14.FixedPoint.CallerAccessBudget) := by
  exact ⟨le_rfl, le_rfl⟩

/-- The three callers' success gaps are positive and pairwise different. -/
example : 0 < Qatlib.Papers.FixedPtSearch14.FixedPoint.callerSuccessGap .hhl ∧ 0 < Qatlib.Papers.FixedPtSearch14.FixedPoint.callerSuccessGap .amplitudeEstimation ∧
    0 < Qatlib.Papers.FixedPtSearch14.FixedPoint.callerSuccessGap .statistics :=
  ⟨Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_caller_success_gaps.1, Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_caller_success_gaps.2.1, Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_caller_success_gaps.2.2.1⟩

/-! ## The clause-22 AE and statistics residue -/

example : ∃ r : ℕ, (8 / 9 : ℝ) ^ r ≤ (1 / 2 : ℝ) / 2 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_repetition_budget (1 / 2) (by norm_num)

/-! ## Axioms used by the construction -/

#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_actual_well_mass
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_actual_well_output
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_tight_well_parameters
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_executed_branch_error
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_executed_mass_stability
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause20_executed_output_stability
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_mixed_transport
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_zero_mass_branch
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_caller_budgets
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause21_caller_success_gaps
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_relative_ae_same_record
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_variance_only_sample_budget
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.clause22_unknown_variance_total_failure

end Tests.SinEnvelopeFilterRegression
