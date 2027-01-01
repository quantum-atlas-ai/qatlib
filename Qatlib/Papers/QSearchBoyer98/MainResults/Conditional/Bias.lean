/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Remainder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# How much earlier a failed trial tends to stop
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
open Optimal

/-- A polynomial lower bound on the normalized deficit from the
unconditional mean. The two terms have geometric sums along the search. -/
def gain (x : ℝ) := x^3/12 + 0.0035*x^5

private theorem polynomial (hx : 0 ≤ x) (hu : x ≤ 1) :
    2*gain x*(2*x+partialSum (2*x) 1 7) ≤
      1-partialSum (2*x) 0 7-x*partialSum (2*x) 1 7 := by
  have h (k : ℕ) (hk : 6 ≤ k) : x^k ≤ x^6 := pow_le_pow_of_le_one hx hu hk
  norm_num [partialSum,term,gain,Finset.sum_range_succ]
  linarith only [h 8 (by decide),h 12 (by decide),h 14 (by decide),h 18 (by decide),
    pow_nonneg hx 6,pow_nonneg hx 10,pow_nonneg hx 16]

theorem gain_nonneg (hx : 0 ≤ x) : 0 ≤ gain x := by
  unfold gain
  positivity

/-- Lower bound without divisions, valid through the crossing point. -/
theorem bias (hx : 0 ≤ x) (hu : x ≤ 1) :
    gain x * (2*(x + sin x*cos x)) ≤ sin x*(sin x-x*cos x) := by
  have hs := (sine_bounds (by linarith : 0 ≤ 2*x) (by linarith)).2
  have hc := cosine_upper (by linarith : 0 ≤ 2*x) (by linarith)
  have h : 2*gain x*(2*x+sin (2*x)) ≤ 1-cos (2*x)-x*sin (2*x) := by
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hs _) (by
      have := gain_nonneg hx
      positivity)).trans ((polynomial hx hu).trans
        (sub_le_sub (sub_le_sub_left hc _) (mul_le_mul_of_nonneg_left hs hx)))
  rw [Real.sin_two_mul,Real.cos_two_mul_eq_one_sub] at h
  linarith only [h]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
