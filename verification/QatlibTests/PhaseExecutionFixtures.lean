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
namespace QatlibTests.PhaseExecutionFixtures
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


/-- The early success path keeps the complete original packet and five counters. -/
theorem early_success_packet_and_counters :
    let r := (produce [1] 0 (1/2)).value
    r.value = some ⟨gone,[]⟩ ∧ r.backendCalls = 0 ∧ r.tableMultiplications = 0 ∧
      r.tested = 1 ∧ r.responseRounds = 0 ∧ r.coefficientVisits = 1 := by
  rw [produce_value]
  have hs : (scoreData [1] 0 ⟨gone,List.replicate 0 gone⟩).1.1 ≤
      (1/2 : ℚ)^phaseToleranceBits (1/2) := by decide +kernel
  simp only [finitePhaseSynthesis, hs, ite_true]
  refine ⟨rfl,?_⟩
  decide +kernel

/-- The entire early success interpreter still pays its represented input and score work. -/
theorem early_success_unit_cost : actualCost unitPrice [1] 0 (1/2) = 13 := by
  decide +kernel

/-- Cartesian enumeration retains ordering and both zero-alphabet boundary cases. -/
theorem enumeration_order_and_empty_boundary :
    (words 2 2).value = [[0,0],[0,1],[1,0],[1,1]] ∧
    (words 0 0).value = [[]] ∧ (words 0 1).value = [] := by
  simp only [words_value]
  decide +kernel

/-- A forged empty log cannot certify the original output under any positive model. -/
theorem forged_empty_log_rejected (model : PriceModel) (p : List ℚ) (d : ℕ) (eps : ℚ) :
    ¬ CertifiedBudget model p d eps ⟨finitePhaseSynthesis p d eps,[]⟩ 0 :=
  no_zero_certified_budget model p d eps _

/-- At tolerance 1/128, every price model pays the actual large table; no grid is run. -/
theorem sign_fixed_tolerance_cost (model : PriceModel) :
    let e := signPhaseInput 1 (1/128)
    524287 ≤ actualCost model e.coeffs e.deg e.tol ∧
      (e.deg+1)*(phaseToleranceBits e.tol+1) = 32 := by
  have hc := (fixed_sign_fallback_cost (1/128) (by norm_num) (by norm_num)).2.1
  have hk : 2^(phaseToleranceBits (1/128)+12)-1 = 524287 := by decide +kernel
  rw [hk] at hc
  have paid := actual_table_counter_paid model (signPhaseInput 1 (1/128)).coeffs
    (signPhaseInput 1 (1/128)).deg (signPhaseInput 1 (1/128)).tol
  rw [hc] at paid
  exact ⟨paid, by decide +kernel⟩

end QatlibTests.PhaseExecutionFixtures
