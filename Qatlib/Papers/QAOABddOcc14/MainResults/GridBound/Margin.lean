/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform margin over the target in (43)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Real (log exp sqrt)

/-- Advantage required by (43), without the additive m/2. -/
def gain (D m : ℕ) : ℝ := m / (101 * sqrt D * log D)

/-- Slack available for turning an expectation into a sampled assignment. -/
def slack (D m : ℕ) : ℝ := m / (20200 * sqrt D * log D)

/-- A factor of two saved in the Taylor remainder leaves slack even after
charging for both grid endpoints. This inequality includes the empty instance. -/
theorem margin {D : ℕ} (hd : 0 < D) (h : 10^9 ≤ log D) (m : ℕ) :
    gain D m + slack D m ≤
      (m:ℝ) / (20 * sqrt D * order D) - m / (2:ℝ) * (9/10)^(order D + 2) := by
  have hx : 0 < log D := by linarith only [h]
  have hk : (0:ℝ) < order D := by unfold order; positivity
  have hc := settings (show 1 ≤ log D by linarith only [h])
  push_cast at hc
  have h₁ : (m:ℝ) / (100 * sqrt D * log D) ≤ m / (20 * sqrt D * order D) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith only [mul_le_mul_of_nonneg_right
      (show (order D:ℝ) ≤ 5 * log D by linarith only [hc]) (Real.sqrt_nonneg (D:ℝ))]
  have h₂ := mul_le_mul_of_nonneg_left (decay hd h) (show 0 ≤ (m:ℝ)/2 by positivity)
  refine le_trans ?_ (sub_le_sub h₁ h₂)
  unfold gain slack
  apply le_of_eq
  field_simp
  ring

/-- For an honest degree bound D ≤ m the expectation exceeds (45) by
at least two equations at the same explicit sufficient threshold. -/
theorem two_le_slack {D m : ℕ} (hd : 0 < D) (h : 10^9 ≤ log D) (hm : D ≤ m) :
    2 ≤ slack D m := by
  have hx : 0 < log D := by linarith only [h]
  have hp : 0 < (D:ℝ) := by exact_mod_cast hd
  have hu : 40400 * log D ≤ sqrt D := by
    rw [← Real.exp_log hp, ← Real.exp_half, Real.log_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (log D/2) (by positivity) 2)
    norm_num [Nat.factorial]
    nlinarith only [hx,mul_le_mul_of_nonneg_right h hx.le]
  unfold slack
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (show (D:ℝ) ≤ m by exact_mod_cast hm)
  nlinarith only [mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg (D:ℝ)),Real.sq_sqrt hp.le]

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
