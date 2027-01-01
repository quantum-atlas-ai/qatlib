/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Centered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A bounded piecewise quadratic approximation of the printed sign

The sign outside the smoothing interval is unchanged, up to a
constant multiple. Quadratic remainders are uniform over all possible
locations of a change of slope. No distributional assumptions enter.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open PredicateFour.CSPFamily

/-- A cutoff at distance T from the origin. -/
def band (T x : ℝ) := if |x| ≤ T then (1:ℝ) else 0

/-- The sign in equation (6.9) with an explicit tie bit. -/
def sign (b : Bool) (x : ℝ) := sgn (Centered.choose b x)

/-- The primitive of a triangle supported on [−T,T], centered at zero. -/
def ramp (T x : ℝ) :=
  (max (x+T) 0)^2 - 2*(max x 0)^2 + (max (x-T) 0)^2 - T^2

/-- The triangular slope of the primitive. -/
def slope (T x : ℝ) := 2*max (T-|x|) 0

/-- Nonnegative weights on all derivative tests. -/
theorem slope_nonneg (T x : ℝ) : 0 ≤ slope T x :=
  mul_nonneg (by norm_num) (le_max_right _ _)

/-- Moving a unit distance changes the slope by at most two. -/
theorem lipschitz (T x y : ℝ) : |slope T x - slope T y| ≤ 2*|x-y| := by
  rw [slope,slope,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by norm_num)
  rw [sub_sub_sub_cancel_left]
  exact (abs_abs_sub_abs_le _ _).trans_eq (abs_sub_comm _ _)

private theorem square (x y : ℝ) :
    0 ≤ (max x 0)^2 - (max y 0)^2 - 2*max y 0*(x-y) ∧
    (max x 0)^2 - (max y 0)^2 - 2*max y 0*(x-y) ≤ (x-y)^2 := by
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy <;>
    simp only [max_eq_left,max_eq_right,hx,hy] <;> constructor <;>
    nlinarith [sq_nonneg (x-y)]

variable {T : ℝ} (hT : 0 ≤ T)
include hT

/-- Three translated positive parts produce the same triangular slope. -/
theorem formula (x : ℝ) :
    slope T x = 2*max (x+T) 0 - 4*max x 0 + 2*max (x-T) 0 := by
  unfold slope
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx,max_eq_right hx,max_eq_right (show x-T ≤ 0 by linarith),
      sub_neg_eq_add,add_comm T x]
    ring
  rw [abs_of_nonneg hx,max_eq_left hx,max_eq_left (show 0 ≤ x+T by linarith)]
  rcases le_total x T with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Uniform second-order remainder, including intervals containing a kink. -/
theorem remainder (x y : ℝ) :
    |ramp T x - ramp T y - slope T y*(x-y)| ≤ 2*(x-y)^2 := by
  have h₁ := square (x+T) (y+T)
  have h₂ := square x y
  have h₃ := square (x-T) (y-T)
  rw [abs_le,formula hT,ramp,ramp]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
