/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Mathlib.Tactic.NormNum.RealSqrt
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.SchattenDiamond

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.FiniteLocc.LOCCProgram.SchattenDiamond

/-!
# GapWave SchattenDiamond regression: concrete instances of the duality bridge and discrimination-event consumers

This file is a strict regression anchor that directly consumes the theorems of
`Qatlib.Concepts.FiniteLocc.LOCCProgram.SchattenDiamond`:

* the factorization amplification identity holds term by term on the 1-dimensional channel;
* the duality bridges `finiteDiamondNorm_le_cbNormDual` / `diamondNorm_le_cbFactorizationNorm` give concrete
  numerical bounds on the identity channel and the scaled channel (the factorization norm
  of the twice-scaled channel is exactly 2);
* the binary POVM discrimination-bias consumer attains the tight bound 2 ≤ 2·1 on the
  identity vs anti-identity channels;
* the feasibility bridge yields finite-value instances of the dual value and the diamond
  norm on the identity channel.

Import wiring by itself is not mathematical completion evidence; every item here is an
actual consumption of established theorems.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Qatlib.Stage.SchattenDiamond.Regression

open Matrix
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

/-- The single-factor factorization of the identity channel: `T X = 1ᴴ · X · 1`. -/
private def factId : Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.CbFactorization
    (LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1) where
  A := fun _ => Matrix.of fun _ _ => (1 : ℂ)
  B := fun _ => Matrix.of fun _ _ => (1 : ℂ)
  repr := by
    intro X
    change X = _
    ext a b
    fin_cases a; fin_cases b; simp [Matrix.mul_apply]

/-- Factorization of the difference of the identity and anti-identity channels,
which amplifies by a factor of 2: `(T − S) X = 2 · X`. -/
private def factDouble : Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.CbFactorization
    ((LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1) -
      (-LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1)) where
  A := fun _ => Matrix.of fun i j => if i = j then (2 : ℂ) else 0
  B := fun _ => Matrix.of fun i j => if i = j then (1 : ℂ) else 0
  repr := by
    intro X
    change X - -X = _
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.mul_apply, map_ofNat, two_mul, mul_comm]

private lemma cbFactorizationNorm_factId :
    Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.cbFactorizationNorm factId = 1 := by
  simp only [Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.cbFactorizationNorm, factId, Fin.sum_univ_one]
  norm_num [Matrix.trace, Matrix.mul_apply]

private lemma cbFactorizationNorm_factDouble :
    Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.cbFactorizationNorm factDouble = 2 := by
  simp only [Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.cbFactorizationNorm, factDouble, Fin.sum_univ_one]
  norm_num [Matrix.trace, Matrix.mul_apply]

/-- Regression: the factorization norm of the identity channel is 1. -/
example : Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.cbFactorizationNorm factId = 1 :=
  cbFactorizationNorm_factId

/-- Regression: the factorization norm of the twice-amplified channel is 2 (`√4 · √1`). -/
example : Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.cbFactorizationNorm factDouble = 2 :=
  cbFactorizationNorm_factDouble

/-- Regression: the duality bridge `finiteDiamondNorm_le_cbNormDual` holds on the identity channel. -/
example : Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm (LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1)
    ≤ Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.cbNormDual
      (LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1) :=
  finiteDiamondNorm_le_cbNormDual _

/-- Regression: the explicit factorization (a nonempty dual-feasible witness) gives
the numerical upper bound 1. -/
example : Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm (LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1)
    ≤ ENNReal.ofReal 1 := by
  refine le_trans (diamondNorm_le_cbFactorizationNorm factId) ?_
  rw [cbFactorizationNorm_factId]

/-- Regression: strict feasibility of the identity channel implies the dual value
is finite (feasibility bridge instance). -/
example : Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.cbNormDual
    (LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1) < ⊤ :=
  cbNormDual_lt_top_of_strictlyFeasible ⟨factId, by
    rw [cbFactorizationNorm_factId]; norm_num⟩

/-- Regression: strict feasibility of the identity channel implies the diamond norm
is finite (feasibility bridge instance). -/
example : Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm
    (LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1) < ⊤ :=
  finiteDiamondNorm_lt_top_of_strictlyFeasible ⟨factId, by
    rw [cbFactorizationNorm_factId]; norm_num⟩

/-- Regression: the binary POVM discrimination bias attains the tight bound
`2 ≤ 2 · traceNorm 1` on the identity vs anti-identity channels with fully biased
effects (`M = 1`), input `X = 1`, and reference dimension `r = 1`. -/
example :
    |(((Matrix.diagonal (fun _ => (1 : ℂ)) :
          Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) *
        Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1)
          (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)).trace).re
      - (((Matrix.diagonal (fun _ => (1 : ℂ)) :
          Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) *
        Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (-LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1)
          (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)).trace).re|
      ≤ 2 * Matrix.traceNorm (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
  have hM : ‖(Matrix.diagonal (fun _ => (1 : ℂ)) :
      Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    simp
  refine le_trans (channel_discrimination_bias_le_factorization
    (LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1)
    (-LinearMap.id : Operator 1 →ₗ[ℂ] Operator 1) factDouble
    (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
    (Matrix.diagonal (fun _ => (1 : ℂ))) hM) ?_
  rw [cbFactorizationNorm_factDouble]

end Qatlib.Stage.SchattenDiamond.Regression
