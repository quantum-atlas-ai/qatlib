/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.PairedSteps

@[expose] public section

/-!
# Lower bound after all two-label passes

The total time is 1/4. Bernoulli's inequality gives a uniform estimate
for every positive integer number of passes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Paired

open Matrix
open scoped Matrix.Norms.L2Operator


private theorem decaying {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  rw [Real.exp_neg, ← one_div]
  refine (one_div_le_one_div_of_le (by positivity : 0 < x + 1)
    (Real.add_one_le_exp x)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_nonneg hx 3]

theorem multiplier_lower {τ a : ℝ} (ht : 0 < τ) (ha : 3 ≤ a ^ 2) :
    Real.exp (-2 * τ) * (1 + (a ^ 2 - 3) * τ ^ 2) ≤ factor a τ := by
  have h := Real.exp_le_one_iff.mpr (show -2 * τ ≤ 0 by linarith)
  have hh := decaying (by positivity : 0 ≤ 2 * τ)
  rw [← neg_mul] at hh
  unfold factor
  linarith only [hh,mul_le_mul_of_nonneg_right h
    (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg τ))]

theorem power_lower {a : ℝ} (ha : 3 ≤ a ^ 2) {n : ℕ} (hn : 0 < n) :
    (a ^ 2 - 3) / (32 * n) ≤ factor a ((1/4) / n) ^ n - Real.exp (-2 * (1/4)) := by
  let τ : ℝ := (1/4) / n
  let b := (a ^ 2 - 3) * τ ^ 2
  have hτ : 0 < τ := by unfold τ; positivity
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg τ)
  have he : Real.exp (-2 * τ) ^ n = Real.exp (-2 * (1/4)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold τ
    field_simp
  have hr := pow_le_pow_left₀ (show 0 ≤ Real.exp (-2 * τ) * (1 + b) by positivity)
    (multiplier_lower hτ ha) n
  rw [mul_pow,he] at hr
  have hu := (mul_le_mul_of_nonneg_left
    (one_add_mul_le_pow (by linarith : -2 ≤ b) n) (Real.exp_pos _).le).trans hr
  have hs : 1/2 ≤ Real.exp (-2 * (1/4)) := by
    linarith only [Real.add_one_le_exp (-2 * (1/4))]
  have hid : (a ^ 2 - 3) / (32 * n) = 1/2 * (n * b) := by
    unfold b τ
    field_simp
    ring
  rw [hid]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  change _ ≤ factor a τ ^ n - _
  linarith only [hu]

end Qatlib.Papers.RepeatedLind23.MainResults.Paired
