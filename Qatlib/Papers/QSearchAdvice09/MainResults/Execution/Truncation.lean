/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Schedule
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform and certain-hit bounds including integer verification

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset

namespace Schedule
variable {n : ℕ} {p : ℝ}

/-- Charge one confirmation even after the exact integer fallback. -/
def fallback (n : ℕ) := Strategy.rotations n + 1

theorem last_cost (hn : 0 < n) :
    (fallback n : ℝ) ≤ 3 * Real.sqrt n := by
  have hu := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hπ := mul_le_mul_of_nonneg_right Real.pi_le_four (Real.sqrt_nonneg (n:ℝ))
  unfold fallback
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [Strategy.rotation_price n,hu,hπ]

theorem ceiling (hn : 0 < n) :
    algThreeK ^ rounds n ≤ algThreeK * Real.sqrt n := by
  unfold rounds
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left (stop_bracket n hn).1 growth

theorem floor (hn : 0 < n) :
    Real.sqrt n < algThreeK ^ rounds n := (stop_bracket n hn).2

theorem universally (hn : 0 < n) (hp : 0 ≤ p) (hu : p ≤ 1) :
    budget p n (fallback n) ≤ 53 * Real.sqrt n := by
  have hr : ∀ j, reach (hit p) j ≤ 1 :=
    prod_one_sub_le_one _ (fun j => (hit_mem hp hu j).1) (fun j => (hit_mem hp hu j).2)
  have hmain : ∑ j ∈ range (rounds n), reach (hit p) j * fee p j ≤
      roundCost algThreeK (rounds n) := by
    refine sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (fee_upper hp j)
      (reach_nonneg _ (fun i => (hit_mem hp hu i).2) _)).trans
        (mul_le_of_le_one_left (by positivity) (hr _))
  have he := (roundCost_le (rounds n)).trans (div_le_div_of_nonneg_right
    (ceiling hn) (sub_nonneg.mpr algThreeK_bounds.1.le))
  have hb := (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (fallback n))
    (hr (rounds n))).trans (last_cost hn)
  refine (add_le_add (hmain.trans he) hb).trans ?_
  have hh : algThreeK / (algThreeK - 1) + 3 ≤ 53 := by norm_num [algThreeK]
  convert mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (n:ℝ)) using 1
  ring

theorem certain (n : ℕ) : budget 1 n (fallback n) = 1 := by
  have h (j : ℕ) : reach (hit 1) (j+1) = 0 := by
    rw [reach,prod_range_succ]
    simp [hit]
  unfold budget
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (started _))]
  · unfold rounds
    simp [h,fee,show reach (hit 1) 0 = 1 by simp [reach]]
  · intro j _ hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [h,zero_mul]

end Schedule

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
