/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.RatioControl

@[expose] public section

/-!
# Summing every retained term at the chosen order

The extra factor K in the estimate after (IV.3) of
[ElgartHagedorn2012SwitchAdiab] is unnecessary. The geometric penalty
from the coefficient proof gives a summable majorant for the full retained
sum for every duration satisfying the threshold.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Truncation

open Majorant Weights

open Finset Real

/-- A sufficient gap-independent constant for (IV.3) at Gevrey exponent α
and radius ρ = 2CR. -/
def threshold (α ρ : ℝ) : ℝ := 9 * ρ ^ 3 * (4 : ℝ) ^ (6 * α)

/-- The time constant is strictly positive at every positive radius. -/
theorem threshold_pos (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < threshold α ρ := by
  unfold threshold
  positivity

variable {α ρ g τ L : ℝ}

/-- The duration lower bound makes the comparison ratio at 4L at most 1/9,
where the application to a small gap takes L equal to the absolute logarithm of g. -/
theorem threshold_ratio (hg : 0 < g) (hτ : 0 < τ) (hL : 0 ≤ L)
    (h : threshold α ρ * (g⁻¹) ^ 2 * L ^ (6 * α) ≤ τ) :
    ratio α ρ g τ (4 * L) ≤ 1 / 9 := by
  rw [ratio, Real.mul_rpow (by norm_num) hL, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hr := mul_le_mul_of_nonneg_right h (sq_nonneg g)
  unfold threshold at hr
  rw [inv_pow] at hr
  convert hr using 1
  · field_simp
  · ring

private theorem single_term {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ)
    (hj : 1 ≤ j) (hj' : r * L ≤ j) :
    (r / 121) ^ j * L ≤ (1 / 2 : ℝ) ^ j := by
  have hi : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hx : r ^ j * L ≤ j := by
    obtain _ | i := j
    · omega
    rw [pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hj' (pow_nonneg hr _)) ?_
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hr hr1)
  calc
    _ = (1 / 121 : ℝ) ^ j * (r ^ j * L) := by rw [div_pow, div_pow, one_pow]; ring
    _ ≤ (1 / 121 : ℝ) ^ j * 2 ^ j :=
      mul_le_mul_of_nonneg_left (hx.trans hi) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) j

/-- The entire instantaneous contribution at the integer optimizer is at most
1/L. The bound is uniform over all larger runtimes, including when they raise
the optimizing truncation order. -/
theorem retained_sum (hα : 1 ≤ α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    (hL : 1 ≤ L) (h : threshold α ρ * (g⁻¹) ^ 2 * L ^ (6 * α) ≤ τ) :
    (∑ i ∈ range (optimal α ρ g τ),
      (τ⁻¹) ^ (i + 1) * bound α ρ g (i + 1) 0) ≤ 1 / L := by
  have hL₀ : 0 < L := by linarith
  have hr := (threshold_ratio hg hτ hL₀.le h).trans (show (1 : ℝ) / 9 ≤ 1 by norm_num)
  rw [le_div_iff₀ hL₀, sum_mul]
  calc
    _ ≤ ∑ i ∈ range (optimal α ρ g τ), (1 / 2 : ℝ) ^ (i + 1) := by
      refine sum_le_sum fun i hi => ?_
      have ht := retained_ratio hα hρ hg hτ hL hr (i + 1) (by omega) (mem_range.mp hi)
      rw [correction_factor]
      exact single_term (ratio_pos α hρ hg hτ (by positivity)).le ht.1 _ (by omega) ht.2
    _ ≤ 1 := by
      simp only [pow_succ, ← sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_right
        (geometric (1 / 2) (by norm_num) (by norm_num) _) (by norm_num)) ?_
      norm_num

end Qatlib.Papers.SwitchAdiab12.MainResults.Truncation
