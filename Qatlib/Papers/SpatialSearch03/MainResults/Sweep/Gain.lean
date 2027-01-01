/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.StateBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sharper correction bounds at large physical hopping rates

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

/-- Multiplication by a lower bound on the current hopping rate
removes the inverse depth from the correction formula. -/
theorem gain_kernel (m : V n d) {g : ℝ} (hy : 0 ≤ y) (hg : 0 < g)
    (hc : g ≤ coupling n d y) :
    g*(kernel m y / depth n d y) ≤ (1+y)^2 := by
  rw [← mul_div_assoc,div_le_iff₀ (depth_pos n d y)]
  refine (mul_le_of_le_one_right hg.le (kernel_range m y).2).trans (hc.trans ?_)
  exact mul_le_mul_of_nonneg_right (by nlinarith : y^2 ≤ (1+y)^2) (depth_pos n d y).le

/-- The ordinary constant absorbs both scaled first-order estimates. -/
theorem pathBound_covers (d : ℕ) :
    2*slopeCap d ≤ pathBound d ∧ 16*slopeCap d^2 ≤ pathBound d := by
  have hx := slopeCap_ge d
  have he := mul_le_mul_of_nonneg_right (energyCap_ge d) (sq_nonneg (slopeCap d))
  unfold pathBound
  constructor <;> nlinarith

/-- The first-order correction is smaller by a factor g wherever
the actual hopping rate is at least g. -/
theorem gain_transport (m : V n d) {g : ℝ} (hy : 0 ≤ y) (hg : 0 < g)
    (hc : g ≤ coupling n d y) :
    |transport m y| ≤ (pathBound d/g)*(1+y)*profile m y := by
  have hk := (kernel_range m y).1
  have hd := depth_pos n d y
  have hp := profile_pos m y
  rw [transport,abs_mul,abs_of_pos (by positivity : 0 < kernel m y / depth n d y)]
  apply le_of_mul_le_mul_left _ hg
  rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hg.ne']
  refine (mul_le_mul_of_nonneg_right (gain_kernel m hy hg hc) (abs_nonneg _)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (tangent_bound m hy) (by positivity : 0 ≤ 1+y),
    mul_le_mul_of_nonneg_right (pathBound_covers d).1
      (by positivity : 0 ≤ (1+y)*profile m y)]

/-- The derivative of the correction gains the same factor in this
part of the path. -/
theorem gain_transportSlope (m : V n d) {g : ℝ} (hy : 0 ≤ y) (hg : 0 < g)
    (hc : g ≤ coupling n d y) : |transportSlope m y| ≤ pathBound d/g*profile m y := by
  have hk := (kernel_range m y).1
  have hd := depth_pos n d y
  have hp := profile_pos m y
  rw [transportSlope,abs_mul,abs_of_pos
    (by positivity : 0 < kernel m y / depth n d y * profile m y)]
  apply le_of_mul_le_mul_left _ hg
  rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hg.ne']
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (gain_kernel m hy hg hc) hp.le) (abs_nonneg _)).trans ?_
  linarith [mul_le_mul_of_nonneg_right (transportFactor_bound m hy) hp.le,
    mul_le_mul_of_nonneg_right (pathBound_covers d).2 hp.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
