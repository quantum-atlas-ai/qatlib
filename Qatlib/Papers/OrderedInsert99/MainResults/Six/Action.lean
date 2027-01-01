/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Unitary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact actions of the two gates on the queried states
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {n k j : ℕ}



/-- Signs of the undisturbed comparison oracle on the doubled list. -/
def sign (i : Z) : ℝ := if i.val < 6 then 1 else -1

theorem sign_diff : diff sign = fun i => 2 * impulse (-1) i := by
  ext i
  have h : ∀ j : Z, ((j = 0 ∧ j.val < 6 ∧ ¬(j-1).val < 6) ∨
      (j = 6 ∧ ¬j.val < 6 ∧ (j-1).val < 6) ∨
      (j ≠ 0 ∧ j ≠ 6 ∧ (j.val < 6 ↔ (j-1).val < 6))) := by decide +kernel
  rw [diff, sign, sign, impulse]
  rcases h i with ⟨hi, _, _⟩|⟨hi, _, _⟩|⟨ha,hb,hc⟩
  · subst i; norm_num
  · subst i; norm_num
  · simp [ha,hb,hc]

theorem sign_half (i : Z) : sign (i+6) = -sign i := by
  have h : ∀ j : Z, (j+6).val < 6 ↔ ¬ j.val < 6 := by decide +kernel
  simp only [sign, h]
  split_ifs <;> first | omega | norm_num

theorem linear (f g x : Column) (s : ℝ) (i : Z) :
    action (fun j => f j/2 + s*g j) x i = action f x i / 2 + s * action g x i := by
  unfold action
  rw [sum_div, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem first_action (v : Vec) (i : Z) : action (first v) sign i = sqrt 6 * minus v i := by
  have he : action (minus v) (diff sign) i = 2 * action (minus v) (impulse (-1)) i := by
    rw [sign_diff, action, action, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  unfold first
  rw [linear (impulse 1) (diff (minus v)), impulse_action, sign_half, swap_diff,
    he, action_impulse, minus_half]
  ring

theorem second_action (v : Vec) (hv : Valid v) (i : Z) :
    action (second v) (plus v) i = impulse 1 i := by
  have he : action (fun j => plus v (-j)) (plus v) i = 2 * impulse 1 i := by
    rw [act_corr]
    simpa only [neg_neg] using (shape v hv i).1
  unfold second
  rw [linear (impulse (-1)) (fun j => plus v (-j)), impulse_action, plus_half, he]
  ring

end Qatlib.Papers.OrderedInsert99.MainResults.Six
