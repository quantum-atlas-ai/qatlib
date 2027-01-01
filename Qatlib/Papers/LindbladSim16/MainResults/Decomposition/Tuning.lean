/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Expansion
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Timing one segment of repeated successful branches

The exact root sets the combined parameter to one quarter. A shorter
requested duration leaves sufficient amplitude to dilute it to one half.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Decomposition

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

namespace Tuning

/-- Positive nth root of four, in exponential form. -/
def target (n : ℕ) := Real.exp (2*Real.log 2 / n)

theorem target_gt {n : ℕ} (hn : 0 < n) : 1 < target n := by
  rw [target,Real.one_lt_exp_iff]
  exact div_pos (mul_pos zero_lt_two (Real.log_pos one_lt_two)) (by positivity)

theorem exp_twice : Real.exp (2*Real.log 2) = 4 := by
  rw [two_mul,Real.exp_add,Real.exp_log zero_lt_two]
  norm_num

theorem target_pow {n : ℕ} (hn : 0 < n) : (target n)^n = 4 := by
  rw [target,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity),exp_twice]

theorem target_le {n : ℕ} (hn : 0 < n) : target n ≤ 4 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [target,← exp_twice]
  exact Real.exp_le_exp.mpr (div_le_self (mul_nonneg zero_le_two
    (Real.log_pos one_lt_two).le) h)

end Tuning

open Tuning

namespace Lists

variable (L : Lists D m q)

/-- Corrected Eq. (70), for one out of n iterations. -/
def duration (n : ℕ) := solve L.scale L.h (target n)

theorem duration_pos (hS : 0 < L.scale) {n : ℕ} (hn : 0 < n) :
    0 < L.duration n := solve_pos hS (target_gt hn)

theorem duration_eq (hS : 0 < L.scale) {n : ℕ} (hn : 0 < n) :
    (L.rows (L.duration n)).weight = target n := by
  rw [L.weight_eq (L.duration_pos hS hn).le]
  exact solve_eq hS (target_gt hn)

/-- The cumulative success parameter is exactly 1/4. -/
theorem quarter (hS : 0 < L.scale) {n : ℕ} (hn : 0 < n) :
    (1/(L.rows (L.duration n)).weight)^n = 1/4 := by
  rw [div_pow,one_pow,L.duration_eq hS hn,target_pow hn]

/-- A shorter prescribed segment has denominator at most four. -/
theorem short_weight {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (h : n*(t*L.scale) ≤ Real.log 2) : (L.rows t).weight ^ n ≤ 4 := by
  refine (pow_le_pow_left₀ (L.weight_pos ht).le (L.weight_exp ht) n).trans ?_
  rw [← Real.exp_nat_mul,← exp_twice,Real.exp_le_exp]
  linarith only [h]

theorem length_bound {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (h : (L.rows t).weight ^ n ≤ 4) : n*(t*L.scale) ≤ 3/2 := by
  have hx := mul_nonneg ht L.scale_nonneg
  have hb := one_add_mul_le_pow (a := 2*(t*L.scale)) (by linarith) n
  have hk := pow_le_pow_left₀ (show 0 ≤ 1+2*(t*L.scale) by positivity) (L.bracket ht).1 n
  linarith only [hb,hk,h]

end Lists

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
