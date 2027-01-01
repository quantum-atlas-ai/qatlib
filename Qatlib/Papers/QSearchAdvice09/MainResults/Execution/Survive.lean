/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Early
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A round near the search scale is reached with fixed probability

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Schedule
variable {n j : ℕ} {p : ℝ}

/-- Summing the early hit bounds geometrically controls all preceding
rounds without assuming independence of cost and success. -/
theorem early_loss (hp : 0 ≤ p) (hu : p ≤ 1) (j : ℕ) :
    1 - reach (hit p) j ≤ 16 * (algThreeK^j)^2 * p := by
  have h0 := fun i => (hit_mem hp hu i).1
  have h1 := fun i => (hit_mem hp hu i).2
  induction j with
  | zero => simp [reach];positivity
  | succ j ih =>
    have hr : reach (hit p) (j+1) = reach (hit p) j * (1-hit p j) := by
      simp only [reach,prod_range_succ]
    have hh := mul_le_of_le_one_left (h0 j) (prod_one_sub_le_one _ h0 h1 j)
    have hc : 21 ≤ 16 * algThreeK ^ 2 := by norm_num [algThreeK]
    have he := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg (algThreeK^j)) hp)
    change reach (hit p) j * hit p j ≤ hit p j at hh
    rw [hr,pow_succ algThreeK j,mul_pow]
    linarith only [ih,hh,he,early_hit hp hu j]

theorem survive (hn : 0 < n) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hj : algThreeK ^ j ≤ scale n p / 8) :
    1/2 ≤ reach (hit p) j := by
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg growth j) hj 2) hp
  linarith only [he,(scales hn hp hu).2.2,early_loss hp hu j]

/-- Pick a round strictly before truncation, within a constant factor of
the per-target scale, and reached with probability at least one half. -/
theorem witness (hn : 0 < n) (hp : 0 ≤ p) (hu : p ≤ 1) (h : 8 ≤ scale n p) :
    ∃ j < rounds n, 1/2 ≤ reach (hit p) j ∧ scale n p ≤ 16 * algThreeK ^ j := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ scale n p / 8 by linarith) algThreeK_bounds.1
  refine ⟨j,?_,survive hn hp hu hj,?_⟩
  · by_contra! ht
    have he := (floor hn).trans_le (pow_le_pow_right₀ algThreeK_bounds.1.le ht)
    linarith only [hj,he,(scales hn hp hu).2.1,h]
  · rw [pow_succ] at hj'
    have hb := mul_le_mul_of_nonneg_left (show algThreeK ≤ 2 by norm_num [algThreeK])
      (pow_nonneg growth j)
    linarith only [hj',hb]

end Schedule

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
