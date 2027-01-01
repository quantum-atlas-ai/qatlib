/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.OptimalTruncation

@[expose] public section

/-!
# Controlling all retained orders from the discrete minimum

The minimizer of [ElgartHagedorn2012SwitchAdiab, (IV.2)] lies before
the ratio exceeds one. The same comparison applies if the runtime is
larger than the threshold and the optimal order grows.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Truncation

open Majorant Weights

variable {α ρ g τ : ℝ}

/-- At positive arguments the ratio governing (IV.2) is positive. -/
theorem ratio_pos (α : ℝ) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    {x : ℝ} (hx : 0 < x) : 0 < ratio α ρ g τ x := by
  unfold ratio
  positivity

/-- With nonnegative α the ratio increases with the nonnegative power index. -/
theorem ratio_mono (hα : 0 ≤ α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ratio α ρ g τ x ≤ ratio α ρ g τ y := by
  unfold ratio
  gcongr

private theorem grows (hα : 0 ≤ α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ) (n : ℕ) :
    comparison α ρ g τ n * ratio α ρ g τ (index (n + 1)) ≤ comparison α ρ g τ (n + 1) := by
  have hx := index_pos n
  have hxy : index n ≤ index (n + 1) := by unfold index; push_cast; linarith
  have hp := ratio_pos α hρ hg hτ hx
  have hx' := index_pos (n + 1)
  have hp' := ratio_pos α hρ hg hτ (index_pos (n + 1))
  have hr := ratio_mono hα hρ hg hτ hx.le hxy
  rw [comparison, comparison, pow_succ, ← mul_assoc]
  gcongr

/-- If the ratio at x=4 is at most one, then it is at most one at the
last index 3N+1 of the chosen positive integer order. This follows by
testing the preceding admissible order. -/
theorem ratio_at_optimal (hα : 0 < α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    (h : ratio α ρ g τ 4 ≤ 1) :
    ratio α ρ g τ (index (optimal α ρ g τ)) ≤ 1 := by
  have he := minimizes hα hρ hg hτ
  have hp := optimal_pos α ρ g τ
  generalize optimal α ρ g τ = N at *
  obtain _ | N := N
  · omega
  obtain _ | n := N
  · norm_num [index]
    exact h
  have hx := (grows hα.le hρ hg hτ (n + 1)).trans (he (n + 1) (by omega))
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (comparison_pos α hρ hg hτ (n + 1))

private theorem scale_power (hα : 1 ≤ α) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x ^ (6 * α) * y ≤ y ^ (6 * α) * x := by
  have hy := hx.trans_le hxy
  have he := Real.rpow_le_rpow hx.le hxy (show 0 ≤ 6 * α - 1 by linarith)
  have ht := mul_le_mul_of_nonneg_right he (mul_pos hx hy).le
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne'] at ht
  convert ht using 1 <;> field_simp

/-- If the comparison ratio is at most one at x = 4L for L ≥ 1, the ratio
at each retained index 3j is at most both one and j/L. -/
theorem retained_ratio (hα : 1 ≤ α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    {L : ℝ} (hL : 1 ≤ L) (h : ratio α ρ g τ (4 * L) ≤ 1)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ optimal α ρ g τ) :
    ratio α ρ g τ (3 * j) ≤ 1 ∧ ratio α ρ g τ (3 * j) * L ≤ j := by
  let y := max (4 * L) (index (optimal α ρ g τ))
  have ha : 0 < α := by linarith
  have hx : 0 < 3 * (j : ℝ) := by
    have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    positivity
  have hxy : 3 * (j : ℝ) ≤ y := by
    refine le_trans ?_ (le_max_right _ _)
    unfold index
    linarith [show (j : ℝ) ≤ optimal α ρ g τ by exact_mod_cast hj']
  have h4 := (ratio_mono ha.le hρ hg hτ (by norm_num : (0 : ℝ) ≤ 4) (by linarith)).trans h
  have hy : ratio α ρ g τ y ≤ 1 := by
    rcases le_total (4 * L) (index (optimal α ρ g τ)) with hm | hm
    · rw [show y = _ from max_eq_right hm]
      exact ratio_at_optimal ha hρ hg hτ h4
    · rwa [show y = _ from max_eq_left hm]
  have hr := (ratio_mono ha.le hρ hg hτ hx.le hxy).trans hy
  refine ⟨hr, ?_⟩
  have hL' : 3 * L ≤ y := le_trans (by linarith : 3 * L ≤ 4 * L) (le_max_left _ _)
  have hs : ratio α ρ g τ (3 * j) * y ≤ ratio α ρ g τ y * (3 * j) := by
    have ht := mul_le_mul_of_nonneg_left (scale_power hα hx hxy)
      (by positivity : 0 ≤ ρ ^ 3 / (τ * g ^ 2))
    unfold ratio
    convert ht using 1 <;> ring
  have ht := mul_le_mul_of_nonneg_left hL' (ratio_pos α hρ hg hτ hx).le
  linarith [mul_le_mul_of_nonneg_right hy hx.le]

end Qatlib.Papers.SwitchAdiab12.MainResults.Truncation
