/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Remainder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rational certificates at the geometric reference phases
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

private theorem periodic (x : ℝ) (n : ℕ) :
    sin ((-1:ℝ)^n*(x-(n:ℝ)*pi)) = sin x := by
  rcases neg_one_pow_eq_or ℝ n with h|h
  · rw [h,one_mul,Real.sin_sub_nat_mul_pi,h,one_mul]
  · rw [h,neg_one_mul,Real.sin_neg,Real.sin_sub_nat_mul_pi,h,neg_one_mul,neg_neg]

/-- Precision needed for a reduced reference phase. -/
def Close (x : ℝ) (n : ℕ) (z : ℝ) : Prop :=
  |(-1:ℝ)^n*(x-(n:ℝ)*pi)-z| ≤ 0.00001

private theorem offset {n : ℕ} {z : ℝ} (h : Close x n z) :
    sin x ≤ sin z + 0.00001 := by
  have he := (Real.abs_sin_sub_sin_le _ _).trans h
  rw [periodic] at he
  linarith only [(le_abs_self _).trans he]

/-- Positive reduced reference. -/
theorem plus (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 2)
    (h : Close x n z) (hc : partialSum z 1 7 + 0.00001 ≤ y) :
    sin x ≤ y := by
  linarith only [offset h,hc,(sine_bounds hz hu).2]

/-- Negative reduced reference. -/
theorem minus (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 2)
    (h : Close x n (-z)) (hc : -partialSum z 1 6 + 0.00001 ≤ y) :
    sin x ≤ y := by
  have he := offset h
  rw [Real.sin_neg] at he
  linarith only [he,hc,(sine_bounds hz hu).1]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
