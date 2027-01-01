/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Enclosures for the basic unsigned operations

The center is interpreted as a real difference in integer units.
The invariant is formulated without division so that addition and the
rounding steps can be treated separately.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Ball

/-- Signed center, in integer units. -/
def center (x : Ball) : ℝ := x.p - (x.n:ℝ)

/-- An interval encloses the exact real number a. -/
def Holds (x : Ball) (a : ℝ) : Prop :=
  |x.center - (unit:ℝ)*a| ≤ x.r

theorem unit_pos : 0 < unit := by unfold unit; positivity

theorem unit_real_pos : 0 < (unit:ℝ) := by exact_mod_cast unit_pos

theorem holds_zero : (0 : Ball).Holds 0 := by
  change |(↑(0:ℕ) : ℝ)-↑(0:ℕ) - unit*0| ≤ ↑(0:ℕ)
  simp

theorem holds_one : (1 : Ball).Holds 1 := by
  change |(unit : ℝ)-↑(0:ℕ) - unit*1| ≤ ↑(0:ℕ)
  simp

variable {x y : Ball} {a b : ℝ}

theorem Holds.add (hx : x.Holds a) (hy : y.Holds b) : (x+y).Holds (a+b) := by
  change |(↑(x.p+y.p:ℕ):ℝ) - ↑(x.n+y.n:ℕ) - unit*(a+b)| ≤ ↑(x.r+y.r:ℕ)
  simp only [Nat.cast_add]
  rw [show ((x.p:ℝ)+y.p)-(x.n+y.n)-unit*(a+b) = (x.center-unit*a)+(y.center-unit*b) by
    unfold center;ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Holds.neg (hx : x.Holds a) : (-x).Holds (-a) := by
  change |(x.n:ℝ)-x.p - unit*(-a)| ≤ ↑x.r
  rw [show (x.n:ℝ)-x.p - unit*(-a) = -(x.center - unit*a) by unfold center;ring,abs_neg]
  exact hx

theorem Holds.sub (hx : x.Holds a) (hy : y.Holds b) : (x-y).Holds (a-b) := by
  rw [sub_eq_add_neg a b]
  exact hx.add hy.neg

theorem Holds.trim (hx : x.Holds a) : x.trim.Holds a := by
  change |(↑(x.p-x.n:ℕ):ℝ)-↑(x.n-x.p:ℕ) - unit*a| ≤ ↑x.r
  have he : (↑(x.p-x.n:ℕ):ℝ)-↑(x.n-x.p:ℕ) = x.center := by
    rcases le_total x.p x.n with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h,center]
      ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h,center,sub_zero]
  rw [he]
  exact hx

theorem Holds.times (hx : x.Holds a) (m : ℕ) : (x.times m).Holds (m*a) := by
  change |(↑(m*x.p:ℕ):ℝ)-↑(m*x.n:ℕ) - unit*(m*a)| ≤ ↑(m*x.r:ℕ)
  simp only [Nat.cast_mul]
  rw [show (m:ℝ)*x.p-m*x.n - unit*(m*a) = m*(x.center-unit*a) by unfold center; ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

theorem Holds.widen (hx : x.Holds a) (he : |a-b| ≤ 1/(unit:ℝ)) :
    x.widen.Holds b := by
  change |x.center-(unit:ℝ)*b| ≤ ↑(x.r+1:ℕ)
  rw [show x.center-(unit:ℝ)*b = x.center-unit*a+unit*(a-b) by ring,Nat.cast_add,Nat.cast_one]
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul,abs_of_pos unit_real_pos,mul_comm]
  exact (le_div_iff₀ unit_real_pos).mp he

theorem Holds.scaled (hx : x.Holds a) : |(unit:ℝ)*a| ≤ x.p + (x.n:ℝ) + x.r := by
  rw [abs_le]
  rw [Holds,abs_le,center] at hx
  constructor <;> linarith

end Ball

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
