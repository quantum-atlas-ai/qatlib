/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Circulant matrices from antipodal impulses and orthogonal components
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}



theorem six_twice (i : Z) : i+6+6 = i := by revert i; decide +kernel

theorem impulse_even (i : Z) : impulse 1 (i+6) = impulse 1 i := (second_half i).1

theorem impulse_odd (i : Z) : impulse (-1) (i+6) = -impulse (-1) i := by
  have he : ∀ t : Z, ((t+6 = 0) ↔ t = 6) ∧ ((t+6 = 6) ↔ t = 0) := by decide +kernel
  simp only [impulse, (he i).1, (he i).2]
  split_ifs <;> norm_num

theorem impulse_rev (s : ℝ) (i : Z) : impulse s (-i) = impulse s i := by
  have h : ∀ p : Z, -p = 6 ↔ p = 6 := by decide +kernel
  simp only [impulse, neg_eq_zero, h]

theorem impulse_corr (s : ℝ) (x : Column) (i : Z) :
    corr (impulse s) x i = x i + s*x (i+6) := by
  simp only [corr, impulse, add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib]
  simp [add_comm]

theorem impulse_action (s : ℝ) (x : Column) (i : Z) :
    action (impulse s) x i = x i + s*x (i+6) := by
  rw [act_corr]
  simp only [impulse_rev, impulse_corr]

theorem action_impulse (s : ℝ) (x : Column) (i : Z) :
    action x (impulse s) i = x i + s*x (i+6) := by
  have h : ∀ p : Z, p-6 = p+6 := by decide +kernel
  simp only [action, impulse, mul_add, mul_ite, mul_zero, mul_one, sum_add_distrib]
  simp [h, mul_comm]

theorem mixed (x : Column) (s r : ℝ) (t : Z) :
    corr (fun i => impulse s i/2 + r*x i) (fun i => impulse s i/2 + r*x i) t =
      corr (impulse s) (impulse s) t / 4 + r^2*corr x x t +
      r/2*(corr (impulse s) x t + corr x (impulse s) t) := by
  unfold corr
  simp only [sum_div, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem backwards (x : Column) (t : Z) :
    corr (fun i => x (-i)) (fun i => x (-i)) t = corr x x t := by
  rw [symmetric x x t]
  apply Fintype.sum_equiv (Equiv.neg Z)
  intro i
  change x (-i) * x (-(i+t)) = x (-i) * x (-i + -t)
  rw [neg_add]

end Qatlib.Papers.OrderedInsert99.MainResults.Six
