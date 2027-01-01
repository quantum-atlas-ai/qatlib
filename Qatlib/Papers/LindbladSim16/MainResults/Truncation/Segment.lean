/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Channel
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Accuracy

@[expose] public section

/-!
# The compressed channel for a short prescribed duration

With n short steps and cutoff selected at amplitude error η, the
physical full-diamond error is at most 5/n + 16η in the useful regime.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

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

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

private theorem scalar_exp : (7/10)^2 * Real.exp ((7/10)^2) ≤ 1 := by
  have he := Real.exp_bound_div_one_sub_of_interval
    (show (0:ℝ) ≤ (7/10)^2 by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans (by norm_num)

variable (L : Lists D m q)

theorem small_geometric {t : ℝ} (ht : 0 ≤ t) (hn : 0 < n)
    (hs : n*(t*L.scale) ≤ Real.log 2) :
    (1+(t*L.spec.size)^2)^n-1 ≤ 1/(n:ℝ) := by
  have hu := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left L.size_bound ht)
    (Nat.cast_nonneg n)).trans hs
  have hx : n*(t*L.spec.size) ≤ 7/10 := by linarith only [hu,Real.log_two_lt_d9]
  exact (geometric_rate hn (mul_nonneg ht L.spec.size_nonneg) hx).trans
    (div_le_div_of_nonneg_right scalar_exp (Nat.cast_nonneg _))

theorem identity_branch (t : ℝ) :
    (L.rows t).coeff (bypass m q).1 (bypass m q).2 = 1 := rfl

/-- An amplified low-weight segment with all integer parameters fixed. -/
def short {t : ℝ} (ht : 0 ≤ t) (hs : n*(t*L.scale) ≤ Real.log 2)
    (η : ℝ) : QuantumChannel D D :=
  channel (L.rows t) (bypass m q) (identity_branch L t) (cutoff η) (L.short_weight ht n hs)

/-- Full diamond distance estimate for the constructed truncated
channel. The cutoff is chosen at target amplitude error η. -/
theorem short_error {t η : ℝ} (ht : 0 ≤ t) (hn : 0 < n)
    (hs : n*(t*L.scale) ≤ Real.log 2) (hη : 0 < η) (h : 1/(n:ℝ)+4*η ≤ 1) :
    finiteDiamondNorm ((short L ht hs η).map - L.spec.flow (n*t) (by positivity)) ≤
      ENNReal.ofReal (5/(n:ℝ)+16*η) := by
  have hg := small_geometric L ht hn hs
  have hd := (L.spec.product_defect ht n).trans hg
  rw [← L.rows_eq t] at hd
  have hc := channel_error (L.rows t) (bypass m q) (identity_branch L t)
    (L.short_weight ht n hs) hη.le (discarded L ht hs hη) hd
  rw [L.rows_eq t] at hc
  have hp := (L.spec.power_diamond ht n).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg zero_le_two))
  refine (diamond_triangle _ (L.spec.step t ^ n) _ (by positivity) (by positivity)
    hc hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₁ := mul_le_mul_of_nonneg_right (add_le_add_right h 2)
    (show 0 ≤ 1/(n:ℝ)+4*η by positivity)
  rw [show 5/(n:ℝ) = 5*(1/(n:ℝ)) by ring]
  linarith only [h₁]

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
