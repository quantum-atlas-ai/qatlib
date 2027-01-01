/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive sequence of short physical durations

Take the explicit inverse fourth power of n+1. Its logarithm
divided by n tends to zero. It also tends to zero, so this sequence
is relevant only when short runs are included in the quantifier.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Real Filter Topology

/-- Physical duration for the counterexample to the unrestricted reading. -/
def duration (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)^4

/-- The duration is strictly positive at every register size. -/
theorem duration_pos (n : ℕ) : 0 < duration n := by unfold duration; positivity

/-- The shifted register size tends to infinity. -/
theorem size_limit : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

/-- This example uses short runs, without a lower bound growing with n. -/
theorem duration_zero : Tendsto duration atTop (𝓝 0) := by
  unfold duration
  simpa [Function.comp_def,one_div,inv_pow] using
    (tendsto_inv_atTop_zero.comp size_limit).pow 4

/-- The logarithmic rate is zero, including with the exact physical units. -/
theorem logarithmic_rate :
    Tendsto (fun n : ℕ => log (duration n) / n) atTop (𝓝 0) := by
  have h := ((tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp size_limit).const_mul
    (-4 : ℝ)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change -4 * (log ((n:ℝ)+1)^1 / (1*((n:ℝ)+1) + -1)) = log (duration n) / n
  rw [duration,one_div,log_inv,log_pow,pow_one,one_mul,add_neg_cancel_right]
  push_cast
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
