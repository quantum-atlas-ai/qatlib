/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Tuning
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Explicit errors in the tuned durations

The estimates for Eqs. (71) and (76) use the actual positive root. The
bound on the accumulated map keeps the geometric Gram correction.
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

open Tuning

private theorem exp_upper {x : ℝ} (hx : 0 ≤ x) (he : Real.exp x ≤ 4) :
    Real.exp x - 1 ≤ x + 4*x^2 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
  have hu : Real.exp x ≤ 1 + 4*x := by
    linarith only [h,mul_le_mul_of_nonneg_left he hx]
  linarith only [h,mul_le_mul_of_nonneg_left hu hx]

namespace Lists

variable (L : Lists D m q)

/-- Quantitative Eq. (71), in units of the input size. -/
theorem duration_error (hS : 0 < L.scale) {n : ℕ} (hn : 0 < n) :
    0 ≤ L.duration n * L.scale - Real.log 2 / n ∧
    L.duration n * L.scale - Real.log 2 / n ≤ 8 * (Real.log 2 / n)^2 := by
  have ht := (L.duration_pos hS hn).le
  have hw := L.duration_eq hS hn
  have ha := L.weight_exp ht
  have hb := (L.bracket ht).1
  rw [hw,target,Real.exp_le_exp] at ha
  rw [hw,target] at hb
  have hx := div_nonneg (mul_nonneg zero_le_two
    (Real.log_pos one_lt_two).le) (show (0:ℝ) ≤ n by positivity)
  have hc := exp_upper hx (target_le hn)
  constructor
  · rw [mul_div_assoc] at ha
    linarith only [ha]
  · rw [mul_div_assoc] at hc hb
    linarith only [hb,hc]

/-- Quantitative Eq. (76) for the total simulated time. -/
theorem total_error (hS : 0 < L.scale) {n : ℕ} (hn : 0 < n) :
    0 ≤ n * L.duration n - Real.log 2 / L.scale ∧
    n * L.duration n - Real.log 2 / L.scale ≤ 8 * (Real.log 2)^2 / (L.scale*n) := by
  have h := L.duration_error hS hn
  have hn' : 0 < (n : ℝ) := by positivity
  have he : n * L.duration n - Real.log 2 / L.scale =
      (n / L.scale) * (L.duration n * L.scale - Real.log 2 / n) := by
    field_simp
  rw [he]
  exact ⟨mul_nonneg (by positivity) h.1,
    (mul_le_mul_of_nonneg_left h.2 (show 0 ≤ n / L.scale by positivity)).trans_eq
      (by field_simp)⟩

/-- Joint bounds for all useful durations, including the exact tuning
and any shorter segment with total coefficient weight at most four. -/
theorem segment {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    (h : (L.rows t).weight ^ n ≤ 4) :
    ‖errorGram (L.spec.kraus t) n‖ ≤ (3/2)^2 * Real.exp ((3/2)^2) / n ∧
    finiteDiamondNorm (L.spec.step t ^ n - L.spec.flow (n*t) (by positivity)) ≤
      ENNReal.ofReal (2 * ((3/2)^2 * Real.exp ((3/2)^2) / n)) := by
  exact L.spec.segment_bounds ht hn ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left L.size_bound ht) (Nat.cast_nonneg n)).trans (L.length_bound ht h))

end Lists

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
