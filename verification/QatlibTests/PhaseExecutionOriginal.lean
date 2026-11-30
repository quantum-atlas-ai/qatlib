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
namespace QatlibTests.PhaseExecutionOriginal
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

/-- Complete fixed OQ source statement with every quantified input and premise. -/
theorem contract_initial_phase_response_endpoint (d : ℕ) :
    (responseP (gaussianRatComplex gone)
      ((List.replicate d gone).map gaussianRatComplex)).eval 1 = 1 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.initial_phase_response_endpoint d

/-- Complete fixed OQ source statement with every quantified input and premise. -/
theorem contract_initial_phase_score_lower (p : List ℚ) (d : ℕ) (μ : ℚ)
    (hdegree : (realTarget p).degree ≤ (d : WithBot ℕ))
    (hmargin : (realTarget p).eval 1 ≤ 1 - (μ : ℝ)) :
    μ ≤ (scoreData p d ⟨gone, List.replicate d gone⟩).1.1 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.initial_phase_score_lower p d μ hdegree hmargin

/-- Complete fixed OQ source statement with every quantified input and premise. -/
theorem contract_finite_phase_rejected_table_cost (p : List ℚ) (d : ℕ) (eps : ℚ)
    (hreject : ¬ (scoreData p d ⟨gone, List.replicate d gone⟩).1.1 ≤
      (1/2 : ℚ) ^ phaseToleranceBits eps) :
    let result := finitePhaseSynthesis p d eps
    result.backendCalls = 1 ∧
    result.tableMultiplications = 2 ^ phaseGridBits d (phaseToleranceBits eps) - 1 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.finite_phase_rejected_table_cost p d eps hreject

/-- Complete fixed OQ source statement with every quantified input and premise. -/
theorem contract_finite_phase_fallback_cost (p : List ℚ) (d : ℕ) (eps μ : ℚ)
    (heps : 0 < eps) (hstrict : eps < μ)
    (hdegree : (realTarget p).degree ≤ (d : WithBot ℕ))
    (hmargin : (realTarget p).eval 1 ≤ 1 - (μ : ℝ)) :
    let result := finitePhaseSynthesis p d eps
    result.backendCalls = 1 ∧
    result.tableMultiplications = 2 ^ phaseGridBits d (phaseToleranceBits eps) - 1 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.finite_phase_fallback_cost p d eps μ heps hstrict hdegree hmargin

/-- Complete fixed OQ source statement with every quantified input and premise. -/
theorem contract_phase_table_reciprocal_size (d : ℕ) (eps : ℚ) (heps : 0 < eps) :
    1 / eps ≤ (2 ^ phaseGridBits d (phaseToleranceBits eps) : ℕ) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.phase_table_reciprocal_size d eps heps

/-- Complete fixed OQ source statement with every quantified input and premise. -/
theorem contract_finite_phase_fallback_reciprocal_cost (p : List ℚ) (d : ℕ) (eps μ : ℚ)
    (heps : 0 < eps) (hstrict : eps < μ)
    (hdegree : (realTarget p).degree ≤ (d : WithBot ℕ))
    (hmargin : (realTarget p).eval 1 ≤ 1 - (μ : ℝ)) :
    (1 : ℚ) / eps ≤ (finitePhaseSynthesis p d eps).tableMultiplications + 1 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.finite_phase_fallback_reciprocal_cost p d eps μ heps hstrict hdegree hmargin

/-- Complete fixed OQ source statement with every quantified input and premise. -/
theorem contract_fixed_sign_fallback_cost (eps : ℚ) (heps : 0<eps) (hsmall : eps<1) :
    let e := signPhaseInput 1 eps
    let actual := finitePhaseSynthesis e.coeffs e.deg e.tol
    actual.backendCalls=1 ∧
      actual.tableMultiplications=2^(phaseToleranceBits eps+12)-1 ∧
      (e.deg+1)*(phaseToleranceBits e.tol+1)<actual.tableMultiplications := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.fixed_sign_fallback_cost eps heps hsmall

/-- Complete fixed Frozen transported output/word statement with every quantified input and premise. -/
theorem contract_traced_rational_phase_synthesis_terminates : ∀ (p : List ℚ) (d : ℕ) (eps : ℚ), 0<eps →
  (realTarget p).degree ≤ (d:WithBot ℕ) →
  Qatlib.Concepts.QspSimulation.Achievability.HasRealParity d (realTarget p) →
  (∀ x ∈ Set.Icc (-1:ℝ) 1, |(realTarget p).eval x| ≤ 1) →
  let result := (produce p d eps).value
  let k := phaseToleranceBits eps
  let N := 2^phaseGridBits d k
  ∃ data : PhaseData, result.value=some data ∧ data.phases.length=d ∧
    ‖gaussianRatComplex data.base‖=1 ∧ (∀ z ∈ data.phases,‖gaussianRatComplex z‖=1) ∧
    (scoreData p d data).1.1 ≤ (1/2:ℚ)^k ∧
    (∀ x ∈ Set.Icc (-1:ℝ) 1,
      |((responseP (gaussianRatComplex data.base) (data.phases.map gaussianRatComplex)).eval (x:ℂ)).re-
        (realTarget p).eval x| ≤ (eps:ℝ)) ∧
    1 ≤ result.tested ∧ result.tested ≤ 1+N^(d+1) ∧
    result.responseRounds=result.tested*d ∧ result.coefficientVisits=result.tested*(d+1) ∧
    (result.backendCalls=0 ∧ result.tableMultiplications=0 ∨
      result.backendCalls=1 ∧ result.tableMultiplications=N-1) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.traced_rational_phase_synthesis_terminates

/-- Complete fixed Frozen transported output/word statement with every quantified input and premise. -/
theorem contract_traced_phase_word_actual_matrix_transform : ∀ (H I O : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (A : Matrix O I ℂ) (U : Matrix H H ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) (p : List ℚ) (d : ℕ) (eps : ℚ),
  ProjectedUnitaryEncoding A U L R → 0<eps → (realTarget p).degree ≤ (d:WithBot ℕ) →
  Qatlib.Concepts.QspSimulation.Achievability.HasRealParity d (realTarget p) →
  (∀ x ∈ Set.Icc (-1:ℝ) 1, |(realTarget p).eval x| ≤ 1) →
  ∃ data : PhaseData, ((produce p d eps).value).value=some data ∧
    let cs := computedPhaseWord (rangeProjector R) (rangeProjector L) data
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs=d ∧ adjointGateCount cs=d+1 ∧
    (d%2=1 → BlockEncoding (oddSingularTransform A (fun x => (((realTarget p).eval x:ℝ):ℂ)))
      (evaluate (parallelOracle U) cs) (averageFrame L) (averageFrame R) 1 (eps:ℝ)) ∧
    (d%2=0 → BlockEncoding (rightSingularTransform A (fun x => (((realTarget p).eval x:ℝ):ℂ)))
      (evaluate (parallelOracle Uᴴ) (computedPhaseWord (rangeProjector L) (rangeProjector R) data))
      (averageFrame R) (averageFrame R) 1 (eps:ℝ)) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.traced_phase_word_actual_matrix_transform

end QatlibTests.PhaseExecutionOriginal
