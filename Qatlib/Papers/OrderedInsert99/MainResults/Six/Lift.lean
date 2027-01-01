/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Solving the linearized equations and bounding the displacement
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}


/-- Linear map defined by the verified rational columns. -/
def offset (x : Vec) : Vec := fun i => ∑ j, column j i * x j

theorem offset_sub (x y : Vec) : offset (x-y) = offset x - offset y := by
  ext i
  simp only [offset, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem offset_bound (x : Vec) : ‖offset x‖ ≤ 18 * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs, offset]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ _ : Fin 6, 3 * ‖x‖) = 18 * ‖x‖ := by simp; ring
  rw [← he]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul (column_bound i j) (entry x j) (abs_nonneg _) (by norm_num)

theorem pair_offset_right (v x : Vec) (k : Fin 6) :
    pair v (offset x) k = ∑ j, pair v (column j) k * x j := by
  simp only [pair, offset, sum_mul]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val+k.val < 6
  · simp only [dite_eq_left h, mul_sum, mul_assoc]
  · simp [h]

theorem pair_offset_left (v x : Vec) (k : Fin 6) :
    pair (offset x) v k = ∑ j, pair (column j) v k * x j := by
  simp only [pair, offset, sum_mul]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val+k.val < 6
  · simp only [dite_eq_left h]
    apply sum_congr rfl
    intro j _
    ring
  · simp [h]

theorem right_inverse (x : Vec) (k : Fin 6) :
    pair center (offset x) k + pair (offset x) center k = x k := by
  rw [pair_offset_right, pair_offset_left, ← sum_add_distrib]
  simp_rw [← add_mul, exact_column]
  simp [ite_mul]

theorem expansion (x : Vec) (k : Fin 6) :
    pair (center + offset x) (center + offset x) k =
      pair center center k + x k + pair (offset x) (offset x) k := by
  rw [add_left, add_right, add_right]
  linarith only [right_inverse x k]

end Qatlib.Papers.OrderedInsert99.MainResults.Six
