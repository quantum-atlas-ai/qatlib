/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.ProfileDeriv
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.SlopeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform control of the normalized tangent and its derivative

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

/-- A weighted logarithmic slope has the same bound as a single slope. -/
theorem meanSlope_bound (n d : ℕ) [NeZero n] (hy : 0 ≤ y) :
    (1+y)*|meanSlope n d y| ≤ slopeCap d := by
  have h := scaled_sum_bound (a:=fun m : V n d => profile m y ^ 2)
    (f:=fun m => logSlope m y) (by positivity : 0 ≤ 1+y) (fun _ => sq_nonneg _)
    (fun m => logSlope_bound m hy)
  rw [profile_sum_sq,mul_one] at h
  exact h

/-- The normalized coordinate has relative slope at most twice the
common first-derivative scale divided by 1+y. -/
theorem relative_bound (m : V n d) (hy : 0 ≤ y) :
    (1+y)*|logSlope m y - meanSlope n d y| ≤ 2*slopeCap d := by
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ 1+y)).trans
    (by linarith [meanSlope_bound n d hy,logSlope_bound m hy])

/-- Uniform second derivative bound for the log of the normalizing length. -/
theorem meanCurve_bound (n d : ℕ) [NeZero n] (hy : 0 ≤ y) :
    (1+y)^2*|meanCurve n d y| ≤ 6*slopeCap d^2 := by
  have h (m : V n d) :
      (1+y)^2 * |logCurve m y + 2*(logSlope m y - meanSlope n d y)*logSlope m y| ≤
        6*slopeCap d^2 := by
    have h0 := (slopeCap_ge d)
    have h1 := mul_le_mul (relative_bound m hy) (logSlope_bound m hy)
      (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [logCurve_bound m hy]
  have he := scaled_sum_bound (a:=fun m : V n d => profile m y ^ 2)
    (f:=fun m => logCurve m y + 2*(logSlope m y - meanSlope n d y)*logSlope m y)
    (sq_nonneg _) (fun _ => sq_nonneg _) h
  rw [profile_sum_sq,mul_one] at he
  exact he

/-- The relative derivative of the reciprocal ground energy stays controlled. -/
theorem depthRatio_bound (n d : ℕ) [NeZero n] (hy : 0 ≤ y) :
    (1+y) * |depthSlope n d y / depth n d y| ≤ slopeCap d := by
  have hd := depth_pos n d y
  rw [abs_div,abs_of_pos hd,← mul_div_assoc,div_le_iff₀ hd]
  exact depthSlope_bound n d hy

/-- Unscaled tangent estimate in a form suitable for summing its squared norm. -/
theorem tangent_bound (m : V n d) (hy : 0 ≤ y) :
    (1+y)*|tangent m y| ≤ 2*slopeCap d*profile m y := by
  rw [tangent,abs_mul,abs_of_pos (profile_pos m y),mul_comm (profile m y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (relative_bound m hy) (profile_pos _ _).le

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
