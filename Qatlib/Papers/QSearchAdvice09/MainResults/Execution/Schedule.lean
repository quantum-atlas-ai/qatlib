/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.AdviceSchedule
public import Qatlib.Papers.QSearchAdvice09.MainResults.AdviceCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sampling before amplification and the inclusive stopping index

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset

namespace Schedule
variable {n : ℕ} {p : ℝ}

/-- The random draw is from {0,...,width−1}, with no random rounding. -/
def width (j : ℕ) := ⌊algThreeK ^ j⌋₊

/-- Round zero and the final logarithmic index are both included. -/
def rounds (n : ℕ) := ⌊Real.logb algThreeK (Real.sqrt n)⌋₊ + 1

theorem growth : 0 ≤ algThreeK := zero_le_one.trans algThreeK_bounds.1.le

theorem nonempty (j : ℕ) : 0 < width j :=
  Nat.floor_pos.mpr (one_le_pow₀ algThreeK_bounds.1.le)

theorem started (n : ℕ) : 1 ≤ rounds n := by unfold rounds;omega

/-- Conditional success given entry to the round, including the first sample. -/
def hit (p : ℝ) (j : ℕ) :=
  1 - (1 - p) * (1 - AdviceSchedule.amplifiedHit p (width j))

/-- Expected calls to the forward preparation oracle or to the verifying
oracle, conditional on reaching this round. -/
def fee (p : ℝ) (j : ℕ) := 1 + (1-p) * AdviceSchedule.verifiedTrialCost (width j)

theorem hit_mem (hp : 0 ≤ p) (hu : p ≤ 1) (j : ℕ) : 0 ≤ hit p j ∧ hit p j ≤ 1 := by
  obtain ⟨ha,hb⟩ := AdviceSchedule.amplifiedHit_mem p (width j)
  have hq : 0 ≤ (1-p) * (1-AdviceSchedule.amplifiedHit p (width j)) :=
    mul_nonneg (by linarith) (by linarith)
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left
    (sub_nonneg.mpr hb) (show 1-p ≤ 1 by linarith)).trans (sub_le_self _ ha)),
    sub_le_self _ hq⟩

theorem hit_ge (hu : p ≤ 1) (j : ℕ) : p ≤ hit p j := by
  unfold hit
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (AdviceSchedule.amplifiedHit_mem p (width j)).1]

theorem hit_ge_trial (hp : 0 ≤ p) (j : ℕ) :
    AdviceSchedule.amplifiedHit p (width j) ≤ hit p j := by
  unfold hit
  nlinarith [mul_nonneg hp (sub_nonneg.mpr (AdviceSchedule.amplifiedHit_mem p (width j)).2)]

theorem fee_upper (hp : 0 ≤ p) (j : ℕ) :
    fee p j ≤ ((width j:ℝ) + 3) / 2 := by
  unfold fee
  rw [AdviceSchedule.verifiedTrialCost_eq _ (nonempty _)]
  nlinarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) (width j))]

theorem geometric (hp : 0 ≤ p) (j : ℕ) : fee p j ≤ 2 * algThreeK ^ j := by
  have h := floor_pow_le algThreeK growth j
  change (width j:ℝ) ≤ _ at h
  linarith only [fee_upper hp j,h,one_le_pow₀ algThreeK_bounds.1.le (n := j)]

/-- One common upper charge. The fallback may include a verification query. -/
def budget (p : ℝ) (n b : ℕ) :=
  (∑ j ∈ range (rounds n), reach (hit p) j * fee p j) +
    reach (hit p) (rounds n) * b

theorem agreement (p : ℝ) (n b : ℕ) :
    budget p n b = AdviceSchedule.adviceExpectedQueries algThreeK p n b := by
  simp only [budget,reach,hit,fee,rounds,width,sub_sub_cancel,
    AdviceSchedule.adviceExpectedQueries,AdviceSchedule.expectedCost,AdviceSchedule.reach]

end Schedule

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
