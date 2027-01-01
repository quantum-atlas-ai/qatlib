/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Corrections.Tuned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quantitative correction to the convergence claim at the start of Section 4.3

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Filter Topology
variable {D m q n : ℕ} {t C a : ℝ}


namespace SegmentParameter

/-- The scalar attached to the all-indicators-zero component of n iterations.
The actual acceptance probability includes the norm of the purified output. -/
def parameter (L : Lists D m q) (n : ℕ) (t : ℝ) := (1/(L.rows t).weight)^n

/-- The cumulative scalar is positive for every list, including zero coefficients. -/
theorem positive (L : Lists D m q) (ht : 0 ≤ t) (n : ℕ) : 0 < parameter L n t :=
  pow_pos (one_div_pos.mpr (L.weight_pos ht)) n

private theorem log_lower (ht : 0 ≤ t) : t - t^2 ≤ Real.log (1+t) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+t by positivity))
  rw [Real.log_inv] at h
  have he : (1+t)⁻¹ ≤ 1-(t-t^2) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [show 0 ≤ t^3 by positivity]
  linarith only [he,h]

/-- The one-step logarithm differs from the first-order rate by at most a square. -/
theorem log_step (L : Lists D m q) (ht : 0 ≤ t) :
    0 ≤ 2*(t*L.scale) - Real.log (L.rows t).weight ∧
    2*(t*L.scale) - Real.log (L.rows t).weight ≤ (2*(t*L.scale))^2 := by
  have hx := mul_nonneg zero_le_two (mul_nonneg ht L.scale_nonneg)
  have h := (log_lower hx).trans (Real.log_le_log (by positivity) (L.bracket ht).1)
  exact ⟨sub_nonneg.mpr ((Real.log_le_iff_le_exp (L.weight_pos ht)).mpr (L.weight_exp ht)),
    by linarith only [h]⟩

/-- Logarithmic error for an arbitrary number of repeated rows. -/
theorem log_bound (L : Lists D m q) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ Real.log (parameter L n t) + 2*L.scale*(n*t) ∧
    Real.log (parameter L n t) + 2*L.scale*(n*t) ≤ (2*L.scale)^2*(n*t)*t := by
  have h := log_step L ht
  rw [parameter,Real.log_pow,one_div,Real.log_inv]
  constructor
  · linarith only [mul_nonneg (Nat.cast_nonneg n) h.1]
  · linarith only [mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg n)]

/-- Before dilution the cumulative parameter is strictly above one quarter on
the open short-segment interval, also for zero scale. -/
theorem short (L : Lists D m q) (ht : 0 ≤ t) (hs : n*t*L.scale < Real.log 2) :
    1/4 < parameter L n t := by
  have hh : Real.log (parameter L n t) > -(2*Real.log 2) := by
    linarith only [hs,(log_bound L ht n).1]
  have he := Real.exp_lt_exp.mpr hh
  rwa [Real.exp_log (positive L ht n),Real.exp_neg,Tuning.exp_twice,← one_div] at he

end SegmentParameter

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
