/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GateEffSim12.MeasureError.RecordDistance
import Qatlib.Papers.GateEffSim12.MeasureError.DepthBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Recursive measurement error regressions

The public API is exercised on two positive-mass branches with distinct target
qubit states, and on a lossy two-step run with two different ideal stopping depths.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GateEffSim12MeasurementRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.GateEffSim12.MainResults.SourceModel (averageTraceDistance)
open Qatlib.Papers.GateEffSim12.MainResults.ErrorBounds (runSeq)
open Qatlib.Papers.GateEffSim12.MeasureError.RecordDistance
open Qatlib.Papers.GateEffSim12.MeasureError.DepthBudget
open scoped ComplexOrder

/-- The qubit density operator for basis state `j`. -/
private noncomputable def basisState (j : Fin 2) : Operator 2 :=
  Matrix.diagonal fun i => if i = j then 1 else 0

/-- Each computational-basis projector is positive with trace one. -/
private theorem basisState_density (j : Fin 2) : IsDensityOperator (basisState j) := by
  unfold basisState
  refine ⟨Matrix.PosSemidef.diagonal (fun i => ?_), ?_⟩
  · split_ifs <;> simp
  · simp

/-- The uncompressed record assigns probabilities one third and two thirds. -/
private noncomputable def p : Bool → ℝ
  | false => 1 / 3
  | true => 2 / 3

/-- The compressed record assigns equal probability to the two branches. -/
private noncomputable def q (_ : Bool) : ℝ := 1 / 2

/-- The target basis state tracks the recorded outcome. -/
private noncomputable def idealState (b : Bool) : Operator 2 := basisState (if b then 1 else 0)

/-- The compressed target basis state reverses the recorded outcome. -/
private noncomputable def actualState (b : Bool) : Operator 2 := idealState (!b)

/-- The full record norm agrees with the branch sum for the two-outcome example. -/
example : (Matrix.blockDiagonal (fun b => p b • idealState b) -
    Matrix.blockDiagonal (fun b => q b • actualState b)).traceNorm =
      averageTraceDistance Bool 2 p q idealState actualState :=
  traceNorm_record_sub_eq_average p q idealState actualState

/-- The different outcome laws have a strictly positive distance bounded by the record error. -/
example : (1 : ℝ) / 3 ≤ averageTraceDistance Bool 2 p q idealState actualState := by
  have h := outcome_l1_le_average p q idealState actualState
    (fun b => basisState_density (if b then 1 else 0))
    (fun b => basisState_density (if !b then 1 else 0))
  norm_num [Fintype.sum_bool, p, q] at h
  exact h

/-- Swapped qubit states satisfy the factor-two conditional-state bound. -/
example : ∑ b, q b * (idealState b - actualState b).traceNorm ≤
    2 * averageTraceDistance Bool 2 p q idealState actualState :=
  weighted_conditional_le_twice_average p q idealState actualState
    (fun b => basisState_density (if b then 1 else 0))
    (fun b => basisState_density (if !b then 1 else 0))

/-- The implemented step loses one eighth of the retained mass. -/
private noncomputable def lossy (_ : ℕ) : Operator 2 →ₗ[ℂ] Operator 2 :=
  (7 / 8 : ℂ) • LinearMap.id

/-- The ideal step preserves the record matrix. -/
private def preserve (_ : ℕ) : Operator 2 →ₗ[ℂ] Operator 2 := LinearMap.id

/-- The continuing mass is full at the first test and one half at the second. -/
private noncomputable def continuing (i : ℕ) (Z : Operator 2) : Operator 2 :=
  if i = 0 then Z else (1 / 2 : ℂ) • Z

/-- The lossy map is a trace norm contraction. -/
private theorem lossy_contract (i : ℕ) (Z : Operator 2) :
    (lossy i Z).traceNorm ≤ Z.traceNorm := by
  change ((7 / 8 : ℂ) • Z).traceNorm ≤ Z.traceNorm
  rw [Matrix.traceNorm_smul, show (7 / 8 : ℂ) = ((7 / 8 : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (7 / 8 : ℝ))]
  nlinarith [Matrix.traceNorm_nonneg Z]

/-- The one-step error is exactly one eighth of the input trace norm. -/
private theorem lossy_error (i : ℕ) (Z : Operator 2) :
    (lossy i Z - preserve i Z).traceNorm = (1 / 8 : ℝ) * Z.traceNorm := by
  change ((7 / 8 : ℂ) • Z - Z).traceNorm = _
  have h : (7 / 8 - 1 : ℂ) • Z = (7 / 8 : ℂ) • Z - Z := by
    rw [sub_smul, one_smul]
  rw [← h, Matrix.traceNorm_smul]
  congr 1
  rw [show (7 / 8 - 1 : ℂ) = ((-(1 / 8 : ℝ) : ℝ) : ℂ) by norm_num,
    Complex.norm_real]
  norm_num [Real.norm_eq_abs]

/-- A basis state starts the two-step run with unit mass. -/
private theorem initial_norm : (basisState 0).traceNorm = 1 := by
  apply Complex.ofReal_injective
  exact ((basisState_density 0).1.traceNorm_eq_trace.trans
    (basisState_density 0).2).trans Complex.ofReal_one.symm

/-- The worst-depth theorem applies with two tests, one located bit, and one level. -/
example : (runSeq lossy (basisState 0) 2 - runSeq preserve (basisState 0) 2).traceNorm ≤
    3 / 4 := by
  have h := worst_depth_error_le lossy preserve (basisState 0) (basisState 0)
    (ε := 1 / 8) (ε₀ := 0) 2 1 1 (by decide) (by norm_num) lossy_contract
    (fun _ _ => le_rfl) initial_norm.le (by simp [Matrix.traceNorm_zero])
    (fun i Z => by rw [lossy_error]; nlinarith [Matrix.traceNorm_nonneg Z])
  norm_num at h
  exact h

/-- With depths one and two of equal mass, the expected-depth estimate improves the budget. -/
example : (runSeq lossy (basisState 0) 2 - runSeq preserve (basisState 0) 2).traceNorm ≤
    1 / 2 := by
  have h := expected_depth_error_le lossy preserve (basisState 0) (basisState 0)
    (ε := 1 / 8) (ε₀ := 0) 2 1 continuing q (fun b => if b then 2 else 1)
    (fun b => if b then 1 else 0) (μ := 1 / 2)
    (fun _ => by norm_num [q]) (by norm_num [q, Fintype.sum_bool])
    (by intro b; cases b <;> decide) (by norm_num [q, Fintype.sum_bool])
    (by norm_num) lossy_contract (fun _ _ => le_rfl) initial_norm.le
    (by simp [Matrix.traceNorm_zero]) (by
      intro i Z
      rw [lossy_error]
      by_cases hi : i = 0
      · simp [continuing, hi]
        nlinarith [Matrix.traceNorm_nonneg Z]
      · simp only [continuing, hi, ite_false, Matrix.traceNorm_smul]
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
        norm_num [Real.norm_eq_abs]
        nlinarith) (by
      intro i hi
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl
      · norm_num [continuing, runSeq, initial_norm, Fintype.sum_bool, q]
      · simp only [runSeq, preserve, LinearMap.id_apply]
        rw [show continuing 1 (basisState 0) = (1 / 2 : ℂ) • basisState 0 by simp [continuing],
          Matrix.traceNorm_smul, initial_norm,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
        norm_num [Fintype.sum_bool, q, Real.norm_eq_abs])
  norm_num at h
  exact h

end QatlibTests.GateEffSim12MeasurementRegression
