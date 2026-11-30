/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Trace
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Rational
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Backend
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Response
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Table
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Search
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Program
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.OriginalContract
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Fallback
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Diagnostic
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Budget
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.LegacyLink
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Certified

@[expose] public section


open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.PhaseExecutionBudget
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.LocalMachine.LocalTransport
open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_produce_value (p : List ℚ) (degree : ℕ) (eps : ℚ) :
    (produce p degree eps).value = finitePhaseSynthesis p degree eps := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.produce_value p degree eps

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_actualCost_certified (model : PriceModel) (p : List ℚ) (degree : ℕ) (eps : ℚ) :
    CertifiedBudget model p degree eps (produce p degree eps) (actualCost model p degree eps) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.actualCost_certified model p degree eps

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_certifiedBudget_sound (model : PriceModel) (p : List ℚ) (degree : ℕ) (eps : ℚ)
    (actual : Run SynthesisResult) (budget : ℕ)
    (h : CertifiedBudget model p degree eps actual budget) :
    actual.value = finitePhaseSynthesis p degree eps ∧ actualCost model p degree eps ≤ budget := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.certifiedBudget_sound model p degree eps actual budget h

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_actualCost_pos (model : PriceModel) (p : List ℚ) (degree : ℕ) (eps : ℚ) :
    0 < actualCost model p degree eps := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.actualCost_pos model p degree eps

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_no_zero_certified_budget (model : PriceModel) (p : List ℚ) (degree : ℕ)
    (eps : ℚ) (actual : Run SynthesisResult) :
    ¬ CertifiedBudget model p degree eps actual 0 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.no_zero_certified_budget model p degree eps actual

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_actual_table_counter_paid (model : PriceModel) (p : List ℚ)
    (degree : ℕ) (eps : ℚ) :
    (finitePhaseSynthesis p degree eps).tableMultiplications ≤
      actualCost model p degree eps := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.actual_table_counter_paid model p degree eps

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_certifiedBudget_pays_table (model : PriceModel) (p : List ℚ) (degree : ℕ)
    (eps : ℚ) (actual : Run SynthesisResult) (budget : ℕ)
    (h : CertifiedBudget model p degree eps actual budget) :
    (finitePhaseSynthesis p degree eps).tableMultiplications ≤ budget := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.certifiedBudget_pays_table model p degree eps actual budget h

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_budgeted_phase_word_actual_matrix_transform : ∀ (H I O : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (A : Matrix O I ℂ) (U : Matrix H H ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) (p : List ℚ) (d : ℕ) (eps : ℚ),
  ProjectedUnitaryEncoding A U L R → 0<eps → (realTarget p).degree ≤ (d:WithBot ℕ) →
  Qatlib.Concepts.QspSimulation.Achievability.HasRealParity d (realTarget p) →
  (∀ x ∈ Set.Icc (-1:ℝ) 1, |(realTarget p).eval x| ≤ 1) →
  ∀ (model : PriceModel) (actual : Run SynthesisResult) (budget : ℕ),
  CertifiedBudget model p d eps actual budget →
  (∃ data : PhaseData, actual.value.value=some data ∧
    let cs := computedPhaseWord (rangeProjector R) (rangeProjector L) data
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs=d ∧ adjointGateCount cs=d+1 ∧
    (d%2=1 → BlockEncoding (oddSingularTransform A (fun x => (((realTarget p).eval x:ℝ):ℂ)))
      (evaluate (parallelOracle U) cs) (averageFrame L) (averageFrame R) 1 (eps:ℝ)) ∧
    (d%2=0 → BlockEncoding (rightSingularTransform A (fun x => (((realTarget p).eval x:ℝ):ℂ)))
      (evaluate (parallelOracle Uᴴ) (computedPhaseWord (rangeProjector L) (rangeProjector R) data))
      (averageFrame R) (averageFrame R) 1 (eps:ℝ))) ∧ charge model actual.events ≤ budget := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.budgeted_phase_word_actual_matrix_transform

end QatlibTests.PhaseExecutionBudget
