/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.KernelBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# First and second logarithmic derivative bounds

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

/-- The rescaled logarithmic slope of one weight is bounded independently
of the side length and frequency. -/
theorem logSlope_bound (m : V n d) (hy : 0 ≤ y) :
    (1+y) * |logSlope m y| ≤ slopeCap d := by
  have he := energy_nonneg m
  have hk := (kernel_range m y).1
  have h : logSlope m y ≤ 0 := by
    rw [logSlope,neg_mul,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  rw [abs_of_nonpos h,logSlope,slopeCap]
  linarith [damped_energy m y,
    mul_nonneg (by positivity : 0 ≤ 1+y) (mul_nonneg he hk.le)]

/-- The rescaled second logarithmic derivative stays bounded even at y=0. -/
theorem logCurve_bound (m : V n d) (hy : 0 ≤ y) :
    (1+y)^2 * |logCurve m y| ≤ 2 * slopeCap d ^ 2 := by
  have he := energy_nonneg m
  have hk := (kernel_range m y).1
  have h1 := pow_le_pow_left₀ (by positivity) (logSlope_bound m hy) 2
  rw [mul_pow,sq_abs] at h1
  have h2 : |logCurve m y| ≤ 2*energy m*kernel m y + logSlope m y^2 := by
    unfold logCurve
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (logSlope m y),mul_nonneg he hk.le]
  have h3 : 4 * energyCap d ≤ slopeCap d ^ 2 := by
    change slopeCap d ≤ _
    exact le_self_pow₀ (slopeCap_ge d) (by decide)
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ?_
  linarith [damped_energy m y]

/-- Multiplying a weighted sum by a common scale preserves a pointwise
absolute bound on the summands after accounting for total weight. -/
theorem scaled_sum_bound {ι : Type} [Fintype ι] {a f : ι → ℝ} {s C : ℝ}
    (hs : 0 ≤ s) (ha : ∀ i, 0 ≤ a i) (h : ∀ i, s * |f i| ≤ C) :
    s * |∑ i, a i * f i| ≤ C * ∑ i, a i := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hs).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (ha i),mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h i) (ha i)

/-- Relative derivative control for the ground energy scale. -/
theorem depthSlope_bound (n d : ℕ) [NeZero n] (hy : 0 ≤ y) :
    (1+y) * |depthSlope n d y| ≤ slopeCap d * depth n d y := by
  rw [depthSlope,depth,abs_div,abs_of_pos (volume_pos n d),← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (scaled_sum_bound (by positivity)
    (fun m => (kernel_range m y).1.le) (fun m => logSlope_bound m hy)) (volume_pos n d).le

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
