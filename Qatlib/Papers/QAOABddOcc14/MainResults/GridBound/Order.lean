/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Search
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# An odd order with at most five natural logarithms worth of samples
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Real (log exp sqrt)

/-- Largest odd degree whose grid of extrema fits the angle budget.
The two endpoints are counted, so degree k takes k+1 settings. -/
def order (D : ℕ) : ℕ := 2 * ⌊(5 * log D - 2) / 2⌋₊ + 1

/-- This truncation always keeps the linear term and only odd powers. -/
theorem order_odd (D : ℕ) : Odd (order D) := ⟨_, rfl⟩

/-- Number of settings in (44), including both endpoints. -/
theorem settings {D : ℕ} (hD : 1 ≤ log D) :
    ((order D + 1 : ℕ) : ℝ) ≤ 5 * log D := by
  have h := Nat.floor_le (show 0 ≤ (5 * log D - 2) / 2 by linarith)
  unfold order
  push_cast
  linarith only [h]

/-- Rounding to an odd degree loses less than one unit in the error exponent. -/
theorem exponent (D : ℕ) : 5 * log D - 1 < ((order D + 2 : ℕ) : ℝ) := by
  have h := Nat.lt_floor_add_one ((5 * log D - 2) / 2)
  unfold order
  push_cast
  linarith only [h]

/-- The decay rate has strict slack above the reciprocal square root scale. -/
theorem rate : log (9/10) ≤ -(51/500 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < sqrt (9/10) by positivity)
  rw [Real.log_sqrt (by norm_num)] at h
  have h' : sqrt (9/10) ≤ 949/1000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  linarith only [h, h']

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
