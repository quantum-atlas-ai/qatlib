/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite head and tail estimates for an intermediate power law

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

theorem divisor (hk : k < -1) : 0 < -(k+1) * 2^k :=
  mul_pos (by linarith) (by positivity)

/-- A one-step estimate at a finite cutoff, before the endpoint is discarded. -/
theorem tail_step (hk : k < -1) (x : ℝ) (hx : 1 ≤ x) :
    x ^ k ≤ (x ^ (k+1) - (x+1) ^ (k+1)) / (-(k+1)*2^k) := by
  have hn : k+1 < 0 := by linarith
  have hd := (rpow_diff_bounds_convex (s := k+1) (Or.inl hn.le) hx).2
  rw [add_sub_cancel_right] at hd
  have he := mul_le_mul_of_nonpos_left
    (rpow_succ_ge_two_mul (by linarith : k ≤ 0) hx) hn.le
  rw [le_div_iff₀ (divisor hk)]
  linarith only [hd,he]

theorem difference (hk : k < -1) (hm : m ≤ n) :
    sumPow k n - sumPow k m ≤
      (((m:ℝ)+1)^(k+1) - ((n:ℝ)+1)^(k+1)) / (-(k+1)*2^k) := by
  induction n,hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs : sumPow k (n+1) = sumPow k n + ((n:ℝ)+1)^k := sum_range_succ _ _
    have hx := tail_step hk ((n:ℝ)+1) (by simp)
    rw [hs,Nat.cast_succ]
    simp only [sub_div] at ih hx ⊢
    linarith only [ih,hx]

theorem tail_upper (hk : k < -1) (hm : m ≤ n) :
    sumPow k n - sumPow k m ≤ ((m:ℝ)+1)^(k+1) / (-(k+1)*2^k) :=
  (difference hk hm).trans (div_le_div_of_nonneg_right
    (sub_le_self _ (by positivity)) (divisor hk).le)

/-- Use separate uniform estimates on the head and tail of an ordered sum.
Only the first n positions of f are ever evaluated in the comparison. -/
theorem split_sum {f g h : ℕ → ℝ} (hm : m ≤ n)
    (hg : ∀ i < n, f i ≤ g i) (hh : ∀ i < n, f i ≤ h i) :
    ∑ i ∈ range n, f i ≤
      ∑ i ∈ range m, g i + ((∑ i ∈ range n, h i) - ∑ i ∈ range m, h i) := by
  induction n,hm using Nat.le_induction with
  | base =>
    rw [sub_self,add_zero]
    exact sum_le_sum fun i hi => hg i (mem_range.mp hi)
  | succ n hn ih =>
    have he := ih (fun i hi => hg i (by omega)) (fun i hi => hh i (by omega))
    rw [sum_range_succ,sum_range_succ h]
    linarith only [he,hh n (by omega)]

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
