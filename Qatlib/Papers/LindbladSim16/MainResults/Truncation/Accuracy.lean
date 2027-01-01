/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Cutoff
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Activity

@[expose] public section

/-!
# The actual prepared Hamming-weight tail

At total dimensionless time at most log 2 the mean is strictly below
3/2. The discarded squared amplitude is small even before dividing by
the product of the row weights.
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

variable (L : Lists D m q)

theorem mean_bound {t : ℝ} (ht : 0 ≤ t) (hs : n*(t*L.scale) ≤ Real.log 2) :
    n*activity L t ≤ 3/2 * Real.log 2 := by
  linarith only [hs,mul_le_mul_of_nonneg_left (activity_bound L ht)
    (Nat.cast_nonneg n)]

/-- The stated single-symbol upper bound of Eq. (103), without
assuming equality of the limiting mean to 3/2. -/
theorem active_probability {t : ℝ} (ht : 0 ≤ t) (hn : 0 < n)
    (hs : n*(t*L.scale) ≤ Real.log 2) :
    activity L t ≤ 3/(2*n) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mean_bound L ht hs,Real.log_two_lt_d9]

theorem tail_size {t : ℝ} (ht : 0 ≤ t) (hs : n*(t*L.scale) ≤ Real.log 2)
    (hh : 1 ≤ h) :
    tail (bypass m q) (law (L.rows t)) n h ≤ 4*4^h/h.factorial := by
  refine tail_bound _ (law_nonneg _) ?_ ?_ ?_ hh
  · rw [total_law]
    exact L.weight_pos ht
  · rw [total_law,activity_law L ht,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (L.weight_pos ht).le
    linarith only [mean_bound L ht hs,Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  · rw [total_law]
    exact L.short_weight ht n hs

theorem discarded {t η : ℝ} (ht : 0 ≤ t) (hs : n*(t*L.scale) ≤ Real.log 2)
    (hη : 0 < η) :
    tail (bypass m q) (law (L.rows t)) n (cutoff η) ≤ η^2 :=
  (tail_size L ht hs (cutoff_pos _)).trans (cutoff_accuracy hη)

/-- The physical probability of an omitted string, after the actual
purifier and coefficient preparations, is at most η². -/
theorem discarded_probability {t η : ℝ} (ht : 0 ≤ t)
    (hs : n*(t*L.scale) ≤ Real.log 2) (hη : 0 < η) :
    (∑ a : Fin n → Option (Fin m) × Label m q, if cutoff η < count (bypass m q) a then
      ‖beforeWord (L.rows t) none (zeroLabel m q) a‖^2 else 0) ≤ η^2 := by
  have he := discarded L ht hs hη
  have hb := div_le_self (tail_nonneg (bypass m q) (law_nonneg (L.rows t)) n (cutoff η))
    (one_le_pow₀ (L.weight_ge ht) (n := n))
  rw [tail,Finset.sum_div] at hb
  simpa only [before_word_law,ite_div,zero_div] using hb.trans he

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
