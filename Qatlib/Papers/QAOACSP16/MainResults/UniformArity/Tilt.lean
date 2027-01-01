/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Bias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential moments of the displacement

At arguments ±1/64 a quadratic Taylor bound captures the drift.
The two constants leave a strict margin on both sides of the unit
interval when there are about N/2 draws.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

private theorem exp_upper {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1+y+y^2 := by
  have h := (abs_le.mp (Real.exp_bound hy (by decide : 0 < 2))).2
  norm_num [Finset.sum_range_succ,Nat.factorial,sq_abs] at h
  linarith only [h,sq_nonneg y]

variable {h : ℕ} (hh : 3 ≤ h)

/-- Positive-direction exponential moment. -/
def plus := (signs hh).expect fun p => Real.exp (shift p/64)

/-- Negative-direction exponential moment. -/
def minus := (signs hh).expect fun p => Real.exp (-shift p/64)

/-- Positivity in the weak form required by the moment products. -/
theorem plus_nonneg : 0 ≤ plus hh :=
  (Avg.constant (signs hh) 0).ge.trans (Avg.mono _ fun _ => Real.exp_nonneg _)

/-- Nonnegativity of the opposite moment. -/
theorem minus_nonneg : 0 ≤ minus hh :=
  (Avg.constant (signs hh) 0).ge.trans (Avg.mono _ fun _ => Real.exp_nonneg _)

/-- The drift toward the interior from the right boundary. -/
theorem plus_bound : plus hh ≤ 1-1/80 := by
  have he (p : Bool) :
      Real.exp (shift p/64) ≤ 1 + (1/64)*shift p + 9/64^2 := by
    refine (exp_upper (by cases p <;> norm_num [shift] : |shift p/64| ≤ 1)).trans ?_
    cases p <;> norm_num [shift]
  have h₁ := Avg.mono (signs hh) he
  rw [Avg.add,Avg.add,Avg.mul,Avg.constant,Avg.constant] at h₁
  unfold plus
  linarith only [h₁,(shift_bounds hh).2]

/-- The moment for the left boundary grows more slowly than the
discount from the additional displacement −N. -/
theorem minus_bound : minus hh ≤ 1+1/36 := by
  have he (p : Bool) :
      Real.exp (-shift p/64) ≤ 1 + (-1/64)*shift p + 9/64^2 := by
    refine (exp_upper (by cases p <;> norm_num [shift] : |-shift p/64| ≤ 1)).trans ?_
    cases p <;> norm_num [shift]
  have h₁ := Avg.mono (signs hh) he
  rw [Avg.add,Avg.add,Avg.mul,Avg.constant,Avg.constant] at h₁
  unfold minus
  linarith only [h₁,(shift_bounds hh).1]

end Qatlib.Papers.QAOACSP16.MainResults.Holes
