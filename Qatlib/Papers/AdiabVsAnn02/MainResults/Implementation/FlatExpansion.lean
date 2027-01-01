/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatCost
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform cubic expansion on every grid

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Filter Set
open scoped Topology ContDiff
variable {n m k j w : ℕ} {s t x y z : ℝ}

namespace Profiles



/-- The leading term is no larger than the floor to the left of the low site. -/
theorem scale_le (hw : w ≤ notch n) : (n:ℝ)^3*shape (w/n) ≤ (n:ℝ)^2 := by
  have hh := mul_le_mul_of_nonneg_left (small hw) (sq_nonneg (n:ℝ))
  convert hh using 1 <;> ring

/-- A ceiling in the ordinary high portion contributes at most one. -/
theorem rounding (n w : ℕ) :
    (n:ℝ)^2+(n:ℝ)^3*shape (w/n) ≤ high n w ∧
    (high n w:ℝ) ≤ (n:ℝ)^2+(n:ℝ)^3*shape (w/n)+1 := by
  have hs : 0 ≤ shape (w/n) := mul_nonneg (expNegInvGlue.nonneg _) (exp_pos _).le
  unfold high
  push_cast
  refine ⟨add_le_add_right (Nat.le_ceil _) _,?_⟩
  rw [add_assoc]
  exact add_le_add_right (Nat.ceil_lt_add_one (by positivity)).le _

/-- Every high cost just before the notch is at most three times the floor. -/
theorem ceiling (hn : 1 ≤ n) (hw : w ≤ notch n) :
    cost n w ≤ 3*(n:ℝ)^2 := by
  have hh := (rounding n w).2
  have hs := scale_le hw
  have he := one_le_pow₀ (n:=2) (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  unfold cost height
  split_ifs <;> push_cast <;> linarith

/-- Uniformity in (27) holds across all weights, including the low sites. -/
theorem expansion : Annealing.Barrier.Expansion cost 3 shape := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro w _
  have he := one_le_pow₀ (n:=2) (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have hs : 0 ≤ shape (w/n) := mul_nonneg (expNegInvGlue.nonneg _) (exp_pos _).le
  have hp : 0 ≤ (n:ℝ)^3*shape (w/n) := by positivity
  have hh := rounding n w
  rw [show (3:ℝ)-1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [abs_le]
  by_cases hw : w = 0
  · simp [hw,cost_zero,root]
  by_cases h : w = notch n
  · have le := scale_le h.le
    simp only [cost,height,ite_eq_right hw,ite_eq_left h,Nat.cast_one]
    constructor <;> linarith
  simp only [cost,height,ite_eq_right hw,ite_eq_right h]
  constructor <;> linarith [hh.1,hh.2]

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
