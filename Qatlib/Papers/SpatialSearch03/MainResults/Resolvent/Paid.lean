/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowDimension
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Resonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corrected classical repetition lower bounds for the search dynamics

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ t : ℝ}

theorem success_pos (hg : 0 < γ) (w : V n d) (t : ℝ) : 0 < success γ w t :=
  sq_pos_of_pos ((inv_pos.mpr (scale_pos n d)).trans_le (signal_floor γ w hg t))

/-- With a unit initialization charge, dimension three costs at least a constant times
n², where N is n³. No asymptotic or near-critical hypothesis is needed. -/
theorem three_paid (hg : 0 < γ) (w : V n 3) (ht : 0 ≤ t) :
    (n : ℝ)^2 / (22 * boxFactor 3 ^ 2) ≤ (1+t) / success γ w t := by
  have hp : 0 < boxFactor 3 := zero_lt_one.trans_le (boxFactor_ge 3)
  have hn := (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)
  rw [div_le_div_iff₀ (by positivity) (success_pos hg w t)]
  apply le_of_mul_le_mul_left _ hn
  linarith [paid_trials γ w ht (three_signal hg w t)]

/-- The corresponding dimension-two bound is of order n²/(1+log n), N=n². -/
theorem two_paid (hg : 0 < γ) (w : V n 2) (ht : 0 ≤ t) :
    (n : ℝ)^2 / (8 * (1 + Real.log n) * boxFactor 2 ^ 2) ≤
      (1+t) / success γ w t := by
  have hp : 0 < boxFactor 2 := zero_lt_one.trans_le (boxFactor_ge 2)
  have hl := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast (NeZero.pos n))
  rw [div_le_div_iff₀ (by positivity) (success_pos hg w t),mul_comm (1+t)]
  exact paid_trials γ w ht (two_signal hg w t)

theorem paid_to_duration (w : V n d) (ht : 1 ≤ t) :
    (1+t) / success γ w t ≤ 2 * (t / success γ w t) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem three_duration (hg : 0 < γ) (w : V n 3) (ht : 1 ≤ t) :
    (n : ℝ)^2 / (22 * boxFactor 3 ^ 2) ≤ 2 * (t / success γ w t) :=
  (three_paid hg w (zero_le_one.trans ht)).trans (paid_to_duration w ht)

theorem two_duration (hg : 0 < γ) (w : V n 2) (ht : 1 ≤ t) :
    (n : ℝ)^2 / (8 * (1 + Real.log n) * boxFactor 2 ^ 2) ≤ 2 * (t / success γ w t) :=
  (two_paid hg w (zero_le_one.trans ht)).trans (paid_to_duration w ht)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
