/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Data
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bilinear expansion of six real autocorrelations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}


/-- The six coefficients of a real polynomial with degree at most five. -/
abbrev Vec := Fin 6 → ℝ

theorem add_left (a b c : Vec) (k : Fin 6) :
    pair (a+b) c k = pair a c k + pair b c k := by
  unfold pair
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp [add_mul]

theorem add_right (a b c : Vec) (k : Fin 6) :
    pair a (b+c) k = pair a b k + pair a c k := by
  unfold pair
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp [mul_add]

theorem delta (a b : Vec) (k : Fin 6) :
    pair a a k - pair b b k = pair (a-b) a k + pair b (a-b) k := by
  have hl := add_left (a-b) b a k
  have hr := add_right b (a-b) b k
  rw [sub_add_cancel] at hl hr
  linarith only [hl,hr]

theorem entry (a : Vec) (i : Fin 6) : |a i| ≤ ‖a‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i

theorem bound (a b : Vec) (k : Fin 6) : |pair a b k| ≤ 6 * ‖a‖ * ‖b‖ := by
  unfold pair
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∑ _ : Fin 6, ‖a‖*‖b‖ = 6 * ‖a‖ * ‖b‖ := by
    simp [mul_assoc]
  rw [← h]
  apply sum_le_sum
  intro i _
  split
  · rw [abs_mul]
    exact mul_le_mul (entry _ _) (entry _ _) (abs_nonneg _) (norm_nonneg _)
  · simp only [abs_zero]
    positivity

theorem change_bound (a b : Vec) (k : Fin 6) :
    |pair a a k - pair b b k| ≤ 6 * ‖a-b‖ * (‖a‖+‖b‖) := by
  rw [delta]
  apply (abs_add_le _ _).trans
  linarith only [bound (a-b) a k, bound b (a-b) k]

end Qatlib.Papers.OrderedInsert99.MainResults.Six
