/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A volume-independent residual bound for ground-state transport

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

/-- The coefficient of the first centred slope decays at least as the
reciprocal of 1+y. -/
theorem transportRate_bound (m : V n d) (hy : 0 ≤ y) :
    (1+y)*|transportRate m y| ≤ 4*slopeCap d := by
  have hx : |transportRate m y| ≤
      2*|logSlope m y| + |meanSlope n d y| + |depthSlope n d y / depth n d y| := by
    rw [transportRate]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] using
      abs_sub (2*logSlope m y) (meanSlope n d y)
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+y)).trans ?_
  linarith [logSlope_bound m hy,meanSlope_bound n d hy,depthRatio_bound n d hy]

/-- The derivative factor loses two powers of the rescaled parameter. -/
theorem transportFactor_bound (m : V n d) (hy : 0 ≤ y) :
    (1+y)^2*|transportFactor m y| ≤ 16*slopeCap d^2 := by
  have h := slopeCap_ge d
  have he := mul_le_mul (transportRate_bound m hy) (relative_bound m hy)
    (by positivity) (by positivity)
  have hu : |transportFactor m y| ≤
      |transportRate m y| * |logSlope m y - meanSlope n d y| +
        (|logCurve m y| + |meanCurve n d y|) := by
    rw [transportFactor,← abs_mul]
    exact (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  linarith [logCurve_bound m hy,meanCurve_bound n d hy]

/-- The reciprocal depth obstruction is at most quadratic, with a
uniform dimension-dependent constant. -/
theorem transport_scale (m : V n d) (hy : 0 ≤ y) :
    kernel m y / depth n d y ≤ energyCap d * (1+y)^2 := by
  rw [div_le_iff₀ (depth_pos n d y)]
  exact (kernel_range m y).2.trans (depth_lower n d hy)

/-- Pointwise control of the correction by the normalized ground profile. -/
theorem transport_bound (m : V n d) (hy : 0 ≤ y) :
    |transport m y| ≤ 2*energyCap d*slopeCap d*(1+y)*profile m y := by
  have hk := (kernel_range m y).1
  have hd := depth_pos n d y
  have ha := energyCap_ge d
  rw [transport,abs_mul,abs_of_pos (by positivity : 0 < kernel m y / depth n d y)]
  refine (mul_le_mul_of_nonneg_right (transport_scale m hy) (abs_nonneg _)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (tangent_bound m hy)
    (by positivity : 0 ≤ energyCap d*(1+y))]

/-- The Euclidean residual can be bounded by a constant independent of
both y and the number of vertices. -/
theorem transportSlope_bound (m : V n d) (hy : 0 ≤ y) :
    |transportSlope m y| ≤ 16*energyCap d*slopeCap d^2*profile m y := by
  have hk := (kernel_range m y).1
  have hd := depth_pos n d y
  have ha := energyCap_ge d
  have hp := profile_pos m y
  rw [transportSlope,abs_mul,abs_of_pos
    (by positivity : 0 < kernel m y / depth n d y * profile m y)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (transport_scale m hy) hp.le) (abs_nonneg _)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (transportFactor_bound m hy)
    (by positivity : 0 ≤ energyCap d*profile m y)]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
