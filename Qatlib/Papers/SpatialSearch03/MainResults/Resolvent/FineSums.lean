/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Fine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform bounds for the shifted first and second reciprocal sums

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ x ε : ℝ}

/-- Relative error of one term in the pole-subtracted secular equation. -/
theorem first_shift {e : ℝ} (he : 0 < e) (hh : ε ≤ 1/2) (hx : |x| ≤ ε*e) :
    |(e * (e-x))⁻¹ - e⁻¹ ^ 2| ≤ 2*ε * e⁻¹ ^ 2 := by
  have h := (ratio_control he hh hx).2
  have heq : (e * (e-x))⁻¹ - e⁻¹ ^ 2 = (e/(e-x)-1) * e⁻¹ ^ 2 := by
    rw [mul_inv,div_eq_mul_inv]
    have hpos : 0 < e-x := by linarith [mul_le_mul_of_nonneg_right hh he.le,le_abs_self x]
    field_simp
  rw [heq,abs_mul,abs_of_nonneg (sq_nonneg (e⁻¹))]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- Relative error for squared reciprocals, which determine both
the derivative of the secular function and eigenstate normalization. -/
theorem second_shift {e : ℝ} (he : 0 < e) (hh : ε ≤ 1/2) (hx : |x| ≤ ε*e) :
    |(e-x)⁻¹ ^ 2 - e⁻¹ ^ 2| ≤ 6*ε * e⁻¹ ^ 2 := by
  obtain ⟨hp,hs⟩ := ratio_control he hh hx
  have hr : e/(e-x) + 1 ≤ 3 := by linarith [(abs_le.mp hs).2]
  have heq : (e-x)⁻¹ ^ 2 - e⁻¹ ^ 2 =
      (e/(e-x)-1) * (e/(e-x)+1) * e⁻¹ ^ 2 := by
    rw [div_eq_mul_inv]
    have hpos : 0 < e-x := by linarith [mul_le_mul_of_nonneg_right hh he.le,le_abs_self x]
    field_simp
    ring
  rw [heq,abs_mul,abs_of_nonneg (sq_nonneg (e⁻¹)),abs_mul,abs_of_pos (by linarith : 0 < e/(e-x)+1)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [mul_le_mul hs hr (by linarith) ((abs_nonneg _).trans hs)]

/-- Shifted second reciprocal sum with the zero Fourier mode excluded. -/
def outerSlope (n d : ℕ) [NeZero n] (x : ℝ) :=
  ∑ m ∈ rest n d, (energy m - x)⁻¹ ^ 2

/-- Error of the analytic continuation of the first-order remainder. -/
theorem Fine.remainder_error (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4) :
    |remainder n d x - width n d ^ 2| ≤ 2*ε * width n d ^ 2 := by
  rw [width_sq,remainder,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun m hm => first_shift (rest_pos hm) a.half (a.relative hx m hm)

/-- The regular part of the squared reciprocal sum is stable on the entire band. -/
theorem Fine.slope_error (a : Fine n d γ ε) (hx : |x| * width n d ≤ 4) :
    |outerSlope n d x - width n d ^ 2| ≤ 6*ε * width n d ^ 2 := by
  rw [width_sq,outerSlope,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun m hm => second_shift (rest_pos hm) a.half (a.relative hx m hm)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
