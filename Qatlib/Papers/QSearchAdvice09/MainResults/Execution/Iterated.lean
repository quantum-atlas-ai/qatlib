/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A harmonic tail with a uniform one-unit logarithmic error

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior.Zipf
open Strategy.Unknown
variable {n : ℕ}

/-- Tail mass in units of the reciprocal normalizing constant. The
additive error stays below one on either side of log H_n. -/
theorem log_tail (hn : 1 ≤ n) :
    Real.log (harmSum n) - 1 ≤ harmSum n - harmSum (threshold n) ∧
    harmSum n - harmSum (threshold n) ≤ 1 + Real.log (harmSum n) := by
  obtain ⟨hp,_,hm,hf⟩ := range_bound hn
  have hh := zero_lt_one.trans_le (harmonic hn).1
  have hn' : 0 < n := hn
  have hp' : 0 < threshold n := hp
  have ha := Real.log_le_log (by positivity) hm
  have hb := Real.log_le_log (by positivity) hf.le
  have hc : Real.log n ≤ harmSum n :=
    (Real.log_le_log (by positivity) (by linarith : (n:ℝ) ≤ n+1)).trans (log_succ_le_harm _)
  rw [Real.log_div (by positivity) hh.ne'] at ha hb
  exact ⟨by linarith only [ha,hc,harm_le_one_add_log (threshold n)],
    by linarith only [hb,harm_le_one_add_log n,log_succ_le_harm (threshold n)]⟩

/-- Harmonic and iterated logarithm comparisons above an explicit
real threshold. -/
theorem logarithms (hn : 1 ≤ n) (he : 2 ≤ Real.log (Real.log n)) :
    0 < Real.log n ∧ Real.log n ≤ harmSum n ∧ harmSum n ≤ 2 * Real.log n ∧
    Real.log (Real.log n) ≤ Real.log (harmSum n) ∧
    Real.log (harmSum n) ≤ 1 + Real.log (Real.log n) := by
  have hn' : 0 < n := hn
  have ha : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have hb : 0 < Real.log n := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,Real.log_zero] at he
      norm_num at he
    exact h
  have hc := Real.log_le_sub_one_of_pos hb
  have hd : Real.log n ≤ harmSum n :=
    (Real.log_le_log (by positivity) (by linarith : (n:ℝ) ≤ n+1)).trans (log_succ_le_harm _)
  have hu : harmSum n ≤ 2 * Real.log n := by linarith [harm_le_one_add_log n]
  have hf := Real.log_le_log (hb.trans_le hd) hu
  rw [Real.log_mul (by norm_num) hb.ne'] at hf
  refine ⟨hb,hd,hu,Real.log_le_log hb hd,?_⟩
  linarith only [hf,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Prior.Zipf

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
