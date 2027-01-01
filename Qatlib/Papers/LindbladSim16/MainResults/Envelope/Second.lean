/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Rate
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Second-order correction to the product Gram bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Envelope

open Qatlib.Papers.LindbladSim16.MainResults.Euler

variable {r : ℕ}

/-- Retain the exponential correction to the geometric upper bound. -/
theorem geometric_second {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n - 1 - n*x ≤ (n*x)^2 * Real.exp (n*x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(n*x))) (Real.exp_pos (n*x)).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
  have hb : Real.exp (n*x) - 1 ≤ n*x * Real.exp (n*x) := by linarith only [h]
  have ha := mul_le_mul_of_nonneg_left hb (show 0 ≤ n*x by positivity)
  linarith only [ha,geometric_bound hx n]

/-- When r steps fit in dimensionless length B, all terms after
the first contribute at most a constant times the inverse square. -/
theorem geometric_rate_second {x B : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (h : r*x ≤ B) :
    (1+x^2)^r - 1 - r*x^2 ≤ B^4 * Real.exp (B^2) / (r:ℝ)^2 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : (r:ℝ)*(r*x^2) ≤ B^2 :=
    (show (r:ℝ)*(r*x^2) = (r*x)^2 by ring).le.trans
      (pow_le_pow_left₀ (by positivity) h _)
  have ha : (r:ℝ)*x^2 ≤ B^2 :=
    (le_mul_of_one_le_left (by positivity) hr').trans hs
  refine (geometric_second (sq_nonneg x) r).trans ?_
  rw [le_div_iff₀ (by positivity),mul_comm _ ((r:ℝ)^2),← mul_assoc,← mul_pow,
    show B^4 = (B^2)^2 by ring]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2)
    (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (sq_nonneg _)

end Qatlib.Papers.LindbladSim16.MainResults.Envelope
