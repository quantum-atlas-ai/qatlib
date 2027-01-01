/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Readout.Physical

@[expose] public section

/-!
# Observed probability and the Gram defect of Euler steps
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Readout

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {D m q r : ℕ} {t : ℝ} {ρ : Operator D}

variable (L : Lists D m q)

/-- Indicator-zero weight on every fresh register, with no
measurement or postselection of the system or purifier. -/
def observed (t : ℝ) (r : ℕ) (X : Operator D) :=
  records (L.rows t) none (zeroLabel m q) r X

theorem observed_probability (ht : 0 ≤ t) (r : ℕ) (hρ : IsDensityOperator ρ) :
    0 ≤ observed L t r ρ ∧ observed L t r ρ ≤ 1 :=
  records_probability (L.rows t) none (zeroLabel m q) (L.weight_pos ht) r hρ

/-- Exact probability without assuming trace preservation of the step. -/
theorem observed_eq (t : ℝ) (r : ℕ) (X : Operator D) :
    observed L t r X = (1/(L.rows t).weight)^r * ((L.spec.step t ^ r) X).trace.re := by
  rw [observed,records_eq,L.rows_eq]
  rfl

theorem gram_trace (S : Spec D m) (t : ℝ) (r : ℕ) (hρ : IsDensityOperator ρ) :
    ((S.step t ^ r) ρ).trace = 1 + (errorGram (S.kraus t) r * ρ).trace := by
  rw [S.step_power,← trace_gain,cyclic,columns_gram,errorGram,Matrix.sub_mul,
    Matrix.one_mul,Matrix.trace_sub,hρ.2,add_sub_cancel]

theorem difference (t : ℝ) (r : ℕ) (hρ : IsDensityOperator ρ) :
    observed L t r ρ - (1/(L.rows t).weight)^r =
      (1/(L.rows t).weight)^r * (errorGram (L.spec.kraus t) r * ρ).trace.re := by
  rw [observed_eq,gram_trace _ t r hρ,Complex.add_re,Complex.one_re]
  ring

/-- Uniform error of the success parameter after any number of steps. -/
theorem error (ht : 0 ≤ t) (r : ℕ) (hρ : IsDensityOperator ρ) :
    |observed L t r ρ - (1/(L.rows t).weight)^r| ≤
      (1/(L.rows t).weight)^r * ‖errorGram (L.spec.kraus t) r‖ := by
  have hp := L.weight_pos ht
  have hn : ρ.traceNorm = 1 := by
    simpa [hρ.2] using!
      congrArg Complex.re hρ.1.traceNorm_eq_trace
  rw [difference _ _ _ hρ,abs_mul,abs_of_nonneg (show 0 ≤ (1/(L.rows t).weight)^r by
    positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
    ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans_eq ?_))
  rw [hn,mul_one]

end Qatlib.Papers.LindbladSim16.MainResults.Readout
