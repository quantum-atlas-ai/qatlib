/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.KernelDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Logarithmic differentiation of the normalized ground profile

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- Logarithmic derivative of the length of the unnormalized kernel. -/
def meanSlope (n d : ℕ) [NeZero n] (y : ℝ) :=
  ∑ m : V n d, profile m y ^ 2 * logSlope m y

/-- Slope of each Fourier coordinate after normalizing the kernel. -/
def tangent (m : V n d) (y : ℝ) :=
  profile m y * (logSlope m y - meanSlope n d y)

/-- Derivative of the logarithmic derivative of the normalizing length. -/
def meanCurve (n d : ℕ) [NeZero n] (y : ℝ) :=
  ∑ m : V n d, profile m y ^ 2 *
    (logCurve m y + 2*(logSlope m y - meanSlope n d y)*logSlope m y)

/-- The profile and its tangent have zero real inner product. -/
theorem profile_tangent (n d : ℕ) [NeZero n] (y : ℝ) :
    ∑ m : V n d, profile m y * tangent m y = 0 := by
  simp only [tangent,← mul_assoc,← sq,mul_sub,sum_sub_distrib,← sum_mul,profile_sum_sq,one_mul]
  exact sub_self _

/-- The same orthogonality holds for the unnormalized kernel. -/
theorem kernel_tangent (n d : ℕ) [NeZero n] (y : ℝ) :
    ∑ m : V n d, kernel m y * tangent m y = 0 := by
  have h := profile_tangent n d y
  simp only [profile,div_mul_eq_mul_div,← sum_div] at h
  exact (div_eq_zero_iff.mp h).resolve_right (lengthScale_pos n d y).ne'

/-- Differentiating the squared length under the finite sum. -/
theorem squareScale_deriv (n d : ℕ) [NeZero n] (y : ℝ) :
    HasDerivAt (fun z => ∑ m : V n d, kernel m z ^ 2)
      (2 * lengthScale n d y ^ 2 * meanSlope n d y) y := by
  rw [meanSlope,mul_sum]
  refine HasDerivAt.fun_sum fun m _ => ?_
  have h := (kernel_deriv m y).fun_pow 2
  have hl := lengthScale_pos n d y
  convert h using 1
  rw [profile]
  norm_num
  field_simp

/-- The normalizing length stays positive through the endpoint, so its
derivative follows directly from the ordinary square-root rule. -/
theorem lengthScale_deriv (n d : ℕ) [NeZero n] (y : ℝ) :
    HasDerivAt (lengthScale n d) (lengthScale n d y * meanSlope n d y) y := by
  have hl := lengthScale_pos n d y
  have he : 0 < ∑ m : V n d, kernel m y ^ 2 := by rw [← lengthScale_sq];positivity
  have h := (squareScale_deriv n d y).sqrt he.ne'
  have hh : 2 * lengthScale n d y ^ 2 * meanSlope n d y /
      (2 * lengthScale n d y) = lengthScale n d y * meanSlope n d y := by field_simp
  unfold lengthScale at hh ⊢
  unfold lengthScale at h
  rwa [hh] at h

/-- The Fourier profile is differentiable for every real parameter. -/
theorem profile_deriv (m : V n d) (y : ℝ) : HasDerivAt (profile m) (tangent m y) y := by
  have hl := lengthScale_pos n d y
  have h := (kernel_deriv m y).div (lengthScale_deriv n d y) hl.ne'
  convert h using 1
  · rfl
  unfold tangent profile
  field_simp

/-- The derivative of the mean slope is obtained by differentiating
the normalized sum with its moving weights. -/
theorem meanSlope_deriv (n d : ℕ) [NeZero n] (y : ℝ) :
    HasDerivAt (meanSlope n d) (meanCurve n d y) y := by
  unfold meanSlope meanCurve
  refine HasDerivAt.fun_sum fun m _ => ?_
  have h := ((profile_deriv m y).fun_pow 2).mul (logSlope_deriv m y)
  convert h using 1
  unfold tangent
  push_cast
  simp only [pow_one]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
