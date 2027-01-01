/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Truncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure products with the extra sample and the rounded fallback

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset

namespace Schedule
variable {n : ℕ} {p : ℝ}

/-- The first sample already charges every target. Its failure factor
cancels the singular threshold near probability one. -/
theorem barrier (hp : 0 < p) (hu : p < 1) :
    ∃ j : ℕ, 1 ≤ j ∧ (1 - hit p 0) * algThreeK ^ j ≤ algThreeK / Real.sqrt p ∧
      ∀ i, j ≤ i → 1 / 4 ≤ hit p i := by
  obtain ⟨j,hj,hpow,hq⟩ := threshold p hp hu
  refine ⟨j,hj,?_,fun i hi => ?_⟩
  · have hs := Real.sqrt_pos.mpr (show 0 < p*(1-p) by positivity)
    have ht := Real.sqrt_pos.mpr hp
    have he : (1-p) / Real.sqrt (p*(1-p)) ≤ 1 / Real.sqrt p := by
      rw [div_le_div_iff₀ hs ht,one_mul]
      apply (sq_le_sq₀ (by positivity) hs.le).mp
      rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hu.le)]
    calc
      _ ≤ (1-p) * (algThreeK / Real.sqrt (p*(1-p))) :=
        mul_le_mul (sub_le_sub_left (hit_ge hu.le 0) _)
          hpow (pow_nonneg growth j) (sub_nonneg.mpr hu.le)
      _ = algThreeK * ((1-p) / Real.sqrt (p*(1-p))) := by ring
      _ ≤ algThreeK * (1 / Real.sqrt p) := mul_le_mul_of_nonneg_left he growth
      _ = _ := by ring
  · refine le_trans ?_ (hit_ge_trial hp.le i)
    rw [AdviceSchedule.amplifiedHit_eq _ hp hu _ (nonempty i)]
    exact hq i hi

/-- The sum of the geometric prefix and the geometric tail. -/
def factor := 1 / (algThreeK-1) + 1 / (1-3*algThreeK/4)

theorem main_cost (hp : 0 ≤ p) (hu : p ≤ 1) {j : ℕ} (hj : 1 ≤ j)
    (hq : ∀ i, j ≤ i → 1 / 4 ≤ hit p i) (m : ℕ) :
    ∑ i ∈ range m, reach (hit p) i * fee p i ≤
      2 * (1 + (1-hit p 0) * algThreeK ^ j * factor) := by
  have h0 := fun i => (hit_mem hp hu i).1
  have h1 := fun i => (hit_mem hp hu i).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (reach_cost_sum _ h0 h1 j hj hq m) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (geometric hp i) (reach_nonneg _ h1 i)

theorem tail_cost (hn : 0 < n) (hp : 0 ≤ p) (hu : p ≤ 1) {j : ℕ} (hj : 1 ≤ j)
    (hq : ∀ i, j ≤ i → 1 / 4 ≤ hit p i) :
    reach (hit p) (rounds n) * (fallback n:ℝ) ≤ 3 * ((1-hit p 0) * algThreeK ^ j) := by
  have h0 := fun i => (hit_mem hp hu i).1
  have h1 := fun i => (hit_mem hp hu i).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (reach_power _ h0 h1 j hj hq (rounds n) (started _)) (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((last_cost hn).trans
    (mul_le_mul_of_nonneg_left (floor hn).le (by norm_num))) (reach_nonneg _ h1 _)

end Schedule

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
