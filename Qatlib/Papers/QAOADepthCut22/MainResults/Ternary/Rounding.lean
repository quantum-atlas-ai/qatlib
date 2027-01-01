/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Containment

@[expose] public section

/-!
# Outward rounding of the dyadic interval products

Dividing the positive and negative terms independently costs less
than one unit in their difference. Rounding the radius costs less
than one further unit. The proof applies to arbitrary positive divisors.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Ball

private theorem floor_bounds (n d : ℕ) (hd : 0 < d) :
    (d:ℝ) * ↑(n/d:ℕ) ≤ n ∧ (n:ℝ) < d * ↑(n/d:ℕ) + d := by
  have e := Nat.mod_add_div n d
  have f := Nat.mod_lt n hd
  have h : d * (n/d) ≤ n ∧ n < d * (n/d) + d := by omega
  exact_mod_cast h

private theorem divide_bound {x : Ball} {z : ℝ} {d : ℕ} (hd : 0 < d)
    (h : |x.center - (d:ℝ)*((unit:ℝ)*z)| ≤ x.r) :
    (x.divide d).Holds z := by
  have hp := floor_bounds x.p d hd
  have hn := floor_bounds x.n d hd
  have hr := floor_bounds x.r d hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [abs_le,center] at h
  simp only [Holds,center,divide,Nat.cast_add,Nat.cast_ofNat,abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hd' <;> linarith

theorem holds_ratio (n d : ℕ) (hd : 0 < d) : (ratio n d).Holds ((n:ℝ)/d) := by
  have hb := floor_bounds (unit*n) d hd
  rw [Nat.cast_mul] at hb
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  simp only [Holds,center,ratio,Nat.cast_zero,Nat.cast_one,sub_zero,abs_le]
  have he : (d:ℝ) * ((unit:ℝ)*((n:ℝ)/d)) = unit*n := by
    rw [mul_left_comm, mul_div_cancel₀ _ hd'.ne']
  constructor <;> apply le_of_mul_le_mul_left _ hd' <;> linarith

variable {x y : Ball} {a b : ℝ}

theorem Holds.divide (hx : x.Holds a) {d : ℕ} (hd : 0 < d) :
    (x.divide d).Holds (a/d) := by
  apply divide_bound hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [mul_left_comm (d:ℝ),mul_div_cancel₀ _ hd'.ne']
  exact hx

private theorem size (x : Ball) : |x.center| ≤ x.p + (x.n:ℝ) := by
  rw [abs_le,center]
  constructor <;> linarith

theorem Holds.mul (hx : x.Holds a) (hy : y.Holds b) : (x*y).Holds (a*b) := by
  refine divide_bound (x := x.product y) unit_pos ?_
  have h₁ := mul_le_mul (size x) (show |y.center-unit*b| ≤ (y.r:ℝ) from hy)
    (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hy.scaled (show |x.center-unit*a| ≤ (x.r:ℝ) from hx)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₁ h₂
  have he : (x.product y).center-unit*((unit:ℝ)*(a*b)) =
      x.center*(y.center-unit*b) + ((unit:ℝ)*b)*(x.center-unit*a) := by
    simp only [center,product,Nat.cast_mul,Nat.cast_add]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  simp only [product,Nat.cast_mul,Nat.cast_add]
  exact add_le_add h₁ h₂

end Ball

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
