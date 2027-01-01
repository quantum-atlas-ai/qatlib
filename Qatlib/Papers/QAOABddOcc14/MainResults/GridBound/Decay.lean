/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing the numerical hypothesis from (43)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Real (log exp sqrt)

/-- An explicit sufficient threshold, chosen for an elementary quadratic
exponential estimate. No attempt is made to minimize this threshold. -/
theorem log_vs_exp {x : ℝ} (h : 10^9 ≤ x) : 10100 * x ≤ exp (x/200) := by
  have hx : 0 ≤ x := by linarith
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (x/200) (show 0 ≤ x/200 by positivity) 2)
  norm_num [Nat.factorial]
  nlinarith only [hx, mul_le_mul_of_nonneg_right h hx]

/-- The geometric error decays strictly faster than the inverse square root. -/
theorem decay_exp {D : ℕ} (h : 10^9 ≤ log D) :
    (9/10 : ℝ)^(order D + 2) ≤ exp (-(log D / 2 + log D / 200)) := by
  have pow_eq : (9/10 : ℝ)^(order D + 2) = exp (((order D + 2 : ℕ) : ℝ) * log (9/10)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [pow_eq, Real.exp_le_exp]
  have h' := mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg (α := ℝ) (order D + 2))
  linarith only [h', h, exponent D]

/-- The unproved numerical premise of the earlier conditional bound follows
for this choice of the number of settings, uniformly over all instances. -/
theorem decay {D : ℕ} (hd : 0 < D) (h : 10^9 ≤ log D) :
    (9/10 : ℝ)^(order D + 2) ≤ 1 / (10100 * sqrt D * log D) := by
  have hx : 0 < log D := by linarith
  refine (decay_exp h).trans ?_
  rw [Real.exp_neg, Real.exp_add, Real.exp_half, Real.exp_log (by positivity), ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show 10100 * sqrt D * log D = sqrt D * (10100 * log D) by ring]
  exact mul_le_mul_of_nonneg_left (log_vs_exp h) (by positivity)

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
