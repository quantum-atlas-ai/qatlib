/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Angles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A closed formula for the forced two-query cosine sum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Obstruction

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


open Real (sin cos)

theorem sin_step (a x : ℝ) :
    sin (a+x) - sin (a-x) = 2 * sin x * cos a := by
  rw [Real.sin_sub_sin, show (a+x-(a-x))/2 = x by ring,
    show (a+x+(a-x))/2 = a by ring]

theorem cos_step (a x : ℝ) :
    cos a - cos (a+2*x) = 2 * sin (a+x) * sin x := by
  rw [Real.cos_sub_cos, show (a+(a+2*x))/2 = a+x by ring,
    show (a-(a+2*x))/2 = -x by ring, Real.sin_neg]
  ring

/-- An identity without divisions by a sine, valid also at the endpoints. -/
theorem weighted (N x : ℝ) (m : ℕ) :
    2 * sin x ^ 2 * (∑ r ∈ range m, (N - 2*r)*cos (r*(2*x))) =
      (N-2*m) * sin (2*m*x-x) * sin x + N*sin x ^ 2 + 1 - cos (2*m*x) := by
  induction m with
  | zero =>
    simp only [sum_range_zero, Nat.cast_zero, mul_zero, zero_mul, zero_sub, sub_zero,
      Real.sin_neg, Real.cos_zero]
    ring
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    rw [show 2*((m:ℝ)+1)*x = 2*m*x+2*x by ring,
      show 2*(m:ℝ)*x+2*x-x = 2*m*x+x by ring,
      show (m:ℝ)*(2*x) = 2*m*x by ring]
    linear_combination
      -((N-2*m)*sin x) * sin_step (2*m*x) x - cos_step (2*m*x) x

theorem sum_eq (n : ℕ) [NeZero n] (θ : ℝ) :
    (∑ r ∈ range n, ((n:ℝ) - 2*r)*cos (r*θ)) = n * (1 + B0fun n θ) := by
  have hn : 0 < n := NeZero.pos _
  rw [← sum_range_add_sum_Ico _ hn, B0fun, mul_add, mul_sum]
  congr 1
  · simp
  · apply sum_congr rfl
    intro i _
    field_simp

/-- The forced cosine polynomial evaluated at twice the half-angle. -/
theorem cosine_formula (n : ℕ) [NeZero n] (x : ℝ) :
    2 * n * sin x ^ 2 * (1 + B0fun n (2*x)) =
      1 - cos (2*n*x) - n*sin x*(sin (2*n*x-x) - sin x) := by
  have h := weighted n x n
  rw [sum_eq] at h
  linarith only [h]

end Qatlib.Papers.OrderedInsert99.MainResults.Obstruction
