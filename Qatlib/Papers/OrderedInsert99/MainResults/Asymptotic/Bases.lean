/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.LowerBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing the natural and binary logarithmic query bounds
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic

open scoped Classical
open Real (sqrt pi)

open Filter Topology
open Real (log logb)


/-- The right side of (1.1), quoted from the earlier general lower bound. -/
def binaryBound (n : ℕ) := logb 2 n / (2 * logb 2 (logb 2 n))

/-- The right side of (2.32), using the natural logarithm twice. -/
def invariantBound (n : ℕ) := log n / (2 * log (log n))

theorem loglog_two_neg : log (log 2) < 0 := by
  apply Real.log_neg (Real.log_pos (by norm_num))
  have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  linarith only [h]

theorem change_base (n : ℕ) (h : 0 < log n) :
    binaryBound n = log n / (2 * (log (log n) - log (log 2))) := by
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  unfold binaryBound logb
  rw [Real.log_div h.ne' h₂.ne', ← mul_div_assoc, div_div_div_cancel_right₀ h₂.ne']

/-- Above the singular range the two displayed lower bounds differ
strictly, despite their equal leading order. -/
theorem compare_bases (n : ℕ) (h : 1 < log n) :
    binaryBound n < invariantBound n := by
  rw [change_base _ (zero_lt_one.trans h), invariantBound]
  apply div_lt_div_of_pos_left (zero_lt_one.trans h)
    (mul_pos (by norm_num) (Real.log_pos h))
  linarith only [loglog_two_neg]

theorem relative (n : ℕ) (h : 1 < log n) :
    binaryBound n / invariantBound n =
      1 / (1 - log (log 2) / log (log n)) := by
  have hp := zero_lt_one.trans h
  have hq := Real.log_pos h
  have hr : 0 < log (log n) - log (log 2) := sub_pos.mpr (loglog_two_neg.trans hq)
  rw [change_base n hp, invariantBound]
  field_simp

/-- The ratio stated in the paragraph after (2.32). -/
theorem ratio_limit :
    Tendsto (fun n : ℕ => binaryBound n / invariantBound n) atTop (𝓝 1) := by
  have hg : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hg
  have h₀ : Tendsto (fun n : ℕ => log (log 2) / log (log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hh
  have h₁ : Tendsto (fun n : ℕ => 1 - log (log 2) / log (log n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h₀
  refine Tendsto.congr' ?_ (show Tendsto (fun n : ℕ => 1 / (1 - log (log 2) / log (log n)))
    atTop (𝓝 1) by simpa only [one_div, inv_one] using h₁.inv₀ one_ne_zero)
  filter_upwards [hg.eventually (eventually_gt_atTop 1)] with n hn
  exact (relative n hn).symm

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
