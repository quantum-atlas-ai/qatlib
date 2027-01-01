/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Dyadic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sharp half-unit rounding test for the actual second pass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

/-- A convenient exact majorant for π/14. -/
def allowance : ℝ := 11/49

/-- The numerical slack at the paper's stated cutoff. -/
theorem small : 0 < allowance ∧ allowance < 1/4 ∧
    (1 + allowance)^2 < 3/2 ∧ pi < allowance * 14 := by
  unfold allowance
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  linarith [Real.pi_lt_d4]

/-- The number 14 is large enough even when an initial estimate replaces
the unknown count. The factor uses the gap between two possible square roots. -/
theorem separation {x y : ℝ} (hx : 0 ≤ x) (h : 1/2 ≤ x^2 - y^2) :
    allowance * (1 + 2 * (x + y)) < x := by
  have hu : (1 + 2*y)^2 ≤ 6*x^2 := by
    linarith only [h,sq_nonneg (y-1)]
  have hp : 0 < x^2 := by linarith only [h,sq_nonneg y]
  have hn : 11 * (1 + 2*y) < 27*x := by
    by_contra! he
    have hz := pow_le_pow_left₀ (by positivity) he 2
    linarith only [hz,hu,hp]
  unfold allowance
  linarith only [hn]

/-- When a nonnegative difference x−y is no larger than the second
amplitude tolerance r, the initial amplitude u may undershoot x by
the full first-stage allowance. The count difference is still < 1/2. -/
theorem half_gap {x y u r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hl : x ≤ u + allowance) (hr : x - y ≤ r) (hc : r*u ≤ allowance) :
    x^2 - y^2 < 1/2 := by
  by_contra! h
  have hp : y ≤ x := by nlinarith
  have hs := separation hx h
  have hd : (x-y) * (x-allowance) ≤ allowance :=
    (mul_le_mul_of_nonneg_left (by linarith only [hl] : x-allowance ≤ u)
      (sub_nonneg.mpr hp)).trans ((mul_le_mul_of_nonneg_right hr hu).trans hc)
  have h₂ := mul_lt_mul_of_pos_left hs (show 0 < x-y by nlinarith)
  linarith only [hd,h₂,mul_le_mul_of_nonneg_left h small.1.le,h]

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
