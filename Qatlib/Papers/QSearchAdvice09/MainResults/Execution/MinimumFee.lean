/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Survive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Payment forced by Algorithm 3 before fallback

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Schedule
variable {n j : ℕ} {p : ℝ}

/-- Sampling is paid before deciding whether to amplify. -/
theorem fee_one (hu : p ≤ 1) (j : ℕ) : 1 ≤ fee p j := by
  unfold fee
  rw [AdviceSchedule.verifiedTrialCost_eq _ (nonempty _)]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (by positivity))

/-- When the first draw misses at least half the time, the verified
trial alone pays at least a quarter of the unrounded width. -/
theorem fee_lower (hu : p ≤ 1/2) (j : ℕ) : algThreeK ^ j / 4 ≤ fee p j := by
  have hl : algThreeK ^ j < (width j:ℝ)+1 := Nat.lt_floor_add_one _
  have hm := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-p by linarith)
    (show 0 ≤ ((width j:ℝ)+1)/2 by positivity)
  rw [fee,AdviceSchedule.verifiedTrialCost_eq _ (nonempty _)]
  linarith only [hl,hm]

/-- Each reached round pays into the common membership count. -/
theorem one_round (hp : 0 ≤ p) (hu : p ≤ 1) (b : ℕ) (hj : j < rounds n) :
    reach (hit p) j * fee p j ≤ budget p n b := by
  have hr := reach_nonneg (hit p) (fun i => (hit_mem hp hu i).2)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (hr _) (Nat.cast_nonneg _))
  exact single_le_sum (fun i _ => mul_nonneg (hr i) (zero_le_one.trans (fee_one hu i)))
    (mem_range.mpr hj)

theorem paid (hp : 0 ≤ p) (hu : p ≤ 1) (n b : ℕ) : 1 ≤ budget p n b := by
  have h := one_round hp hu b (started n)
  rw [show reach (hit p) 0 = 1 by simp [reach],one_mul] at h
  exact (fee_one hu _).trans h

/-- A size-independent lower comparison for the inclusive Algorithm 3
schedule, without charging any particular fallback. -/
theorem budget_scale (hn : 0 < n) (hp : 0 ≤ p) (hu : p ≤ 1) (b : ℕ) :
    scale n p ≤ 128 * budget p n b := by
  rcases le_total 8 (scale n p) with h|h
  · have hq : p ≤ 1/2 := by
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) hp
      linarith only [h₂,(scales hn hp hu).2.2]
    obtain ⟨j,hj,hr,hw⟩ := witness hn hp hu h
    have he := mul_le_mul hr (fee_lower hq j)
      (div_nonneg (pow_nonneg growth j) (by norm_num)) (by linarith only [hr])
    linarith only [hw,he,one_round hp hu b hj]
  · linarith only [h,paid hp hu n b]

end Schedule

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
