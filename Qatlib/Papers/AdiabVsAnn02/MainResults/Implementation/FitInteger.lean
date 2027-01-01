/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Outward bounds for the scaled sufficient statistics

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

/-- Closed interval with integer endpoints, evaluated without rounding. -/
structure Box where
  /-- Lower endpoint. -/
  lo : ℤ
  /-- Upper endpoint. -/
  hi : ℤ
  deriving DecidableEq

namespace Box

/-- Encoded real quantity with both directed inequalities. -/
def Has (I : Box) (x : ℝ) := (I.lo:ℝ) ≤ x ∧ x ≤ (I.hi:ℝ)

/-- Degenerate interval. -/
def exactInt (k : ℤ) : Box := ⟨k,k⟩

/-- Directed addition. -/
def plus (I J : Box) : Box := ⟨I.lo+J.lo,I.hi+J.hi⟩

/-- Directed subtraction. -/
def minus (I J : Box) : Box := ⟨I.lo-J.hi,I.hi-J.lo⟩

/-- Product of two intervals of arbitrary sign. -/
def times (I J : Box) : Box :=
  ⟨min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)),
   max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))⟩

/-- An integer is contained in its singleton. -/
theorem integer (k : ℤ) : (exactInt k).Has (k:ℝ) := ⟨le_rfl,le_rfl⟩

variable {I J : Box}

/-- Correctness of interval addition. -/
theorem Has.plus (hx : I.Has x) (hy : J.Has y) : (I.plus J).Has (x+y) := by
  simp only [Box.plus,Has,Int.cast_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

/-- Correctness of interval subtraction. -/
theorem Has.minus (hx : I.Has x) (hy : J.Has y) : (I.minus J).Has (x-y) := by
  simp only [Box.minus,Has,Int.cast_sub]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

private theorem between (hx : a ≤ x) (hy : x ≤ b) (y : ℝ) :
    min (a*y) (b*y) ≤ x*y ∧ x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with h|h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx h),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hy h)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hy h),
    le_max_of_le_left (mul_le_mul_of_nonpos_right hx h)⟩

/-- Correctness of the four-corner formula. -/
theorem Has.times (hx : I.Has x) (hy : J.Has y) : (I.times J).Has (x*y) := by
  have hl := between hy.1 hy.2 (I.lo:ℝ)
  have hu := between hy.1 hy.2 (I.hi:ℝ)
  rw [mul_comm _ (I.lo:ℝ),mul_comm _ (I.lo:ℝ),mul_comm _ (I.lo:ℝ)] at hl
  rw [mul_comm _ (I.hi:ℝ),mul_comm _ (I.hi:ℝ),mul_comm _ (I.hi:ℝ)] at hu
  have he := between hx.1 hx.2 y
  unfold Has Box.times
  dsimp only
  push_cast
  exact ⟨(min_le_min hl.1 hu.1).trans he.1,he.2.trans (max_le_max hl.2 hu.2)⟩

end Box

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
