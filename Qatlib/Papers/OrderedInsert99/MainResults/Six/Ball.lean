/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Lift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A contraction on a small closed ball of residual coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}



/-- Radius in the coordinates of the six equations. -/
def radius : ℝ := 1 / 100000000000

/-- A fixed point makes the corrected factor solve the nonlinear equations. -/
def adjust (x : Vec) : Vec := fun i => -residual i - pair (offset x) (offset x) i

theorem radius_pos : 0 < radius := by norm_num [radius]

theorem small_offset {x : Vec} (h : ‖x‖ ≤ radius) :
    ‖offset x‖ ≤ 1 / 1000000000 := by
  refine (offset_bound x).trans ?_
  unfold radius at h
  linarith only [h]

theorem into {x : Vec} (h : ‖x‖ ≤ radius) : ‖adjust x‖ ≤ radius := by
  apply (pi_norm_le_iff_of_nonneg radius_pos.le).mpr
  intro i
  rw [adjust, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  have hh := small_offset h
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  unfold radius
  linarith only [hs, residual_bound i, bound (offset x) (offset x) i]

theorem lipschitz {x y : Vec} (hx : ‖x‖ ≤ radius) (hy : ‖y‖ ≤ radius) :
    ‖adjust x - adjust y‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs, adjust, sub_sub_sub_cancel_left]
  rw [abs_sub_comm]
  apply (change_bound _ _ _).trans
  have h : ‖offset x - offset y‖ ≤ 18 * ‖x-y‖ := by
    rw [← offset_sub]
    exact offset_bound _
  have he := add_le_add (small_offset hx) (small_offset hy)
  calc
    _ ≤ 6 * (18 * ‖x-y‖) * (1 / 1000000000 + 1 / 1000000000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) he (by positivity) (by positivity)
    _ ≤ _ := by linarith only [norm_nonneg (x-y)]

end Qatlib.Papers.OrderedInsert99.MainResults.Six
