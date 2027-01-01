/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Split
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All unknown-advice power-law bounds with no cost hypotheses

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

/-- A constant independent of n for the middle regime. -/
def coefficient (k : ℝ) :=
  253 * (2^(k/2+1) / ((k/2+1) * 2^(k/2))) + 159 / (-(k+1) * 2^k)

/-- The head and tail have the same growth at this cutoff. This argument
does not approximate the location where the mass crosses 1/n. -/
theorem middle_bound (ha : -2 < k) (hb : k < -1) (hn : 1 ≤ n) :
    T k n ≤ coefficient k * (n:ℝ)^(-(1/2+1/k)) := by
  have hh : 0 < k/2+1 := by linarith
  have hm := (cutoff_bounds hb hn).1
  have hu := (sumPow_upper_neg (show -1 < k/2 by linarith)
    (by linarith) (cutoff k n)).trans
    (div_le_div_of_nonneg_right (head_scale hb ha hn) (by positivity))
  have ht := mul_le_mul_of_nonneg_left (tail_upper hb hm) (Real.sqrt_nonneg (n:ℝ))
  rw [← mul_div_assoc] at ht
  have hv := ht.trans (div_le_div_of_nonneg_right (tail_scale hb hn) (divisor hb).le)
  refine (split (by linarith) hn hm).trans ?_
  rw [mul_assoc (159:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 253))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 159))).trans ?_
  unfold coefficient
  exact le_of_eq (by ring)

theorem middle (ha : -2 < k) (hb : k < -1) :
    IsBigO atTop (T k) (fun n => (n:ℝ)^(-(1/2+1/k))) := by
  refine IsBigO.of_bound (coefficient k) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : 0 ≤ T k n := total_nonneg (law hn k)
  rw [Real.norm_of_nonneg h,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact middle_bound ha hb hn

/-- Proposition 3.4 for the actual sum of all three types of queries.
There are no asymptotic cost assumptions on the input. -/
theorem unknown_regimes (k : ℝ) :
    ((-1 ≤ k ∧ k < 0) → IsBigO atTop (T k) (fun n => Real.sqrt (n:ℝ))) ∧
    ((-2 < k ∧ k < -1) → IsBigO atTop (T k) (fun n => (n:ℝ)^(-(1/2+1/k)))) ∧
    (k = -2 → IsBigO atTop (T k) (fun n => Real.log (n:ℝ))) ∧
    (k < -2 → IsBigO atTop (T k) (fun _ => (1:ℝ))) := by
  refine ⟨fun _ => uniform_growth k,fun h => middle h.1 h.2,?_,
    fun h => (controlled k).trans (tstarBound_isBigO_one h)⟩
  rintro rfl
  exact (controlled _).trans tstarBound_isBigO_log

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
