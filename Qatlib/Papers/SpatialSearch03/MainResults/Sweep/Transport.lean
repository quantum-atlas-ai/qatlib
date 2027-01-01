/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.ProfileBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Explicit solution of the shifted tangent equation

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

/-- The first adiabatic correction, expressed in modes with their fixed
mark phase removed. -/
def transport (m : V n d) (y : ℝ) := kernel m y / depth n d y * tangent m y

/-- The logarithmic slope of the coefficient in front of the centred
frequency derivative. -/
def transportRate (m : V n d) (y : ℝ) :=
  2*logSlope m y - meanSlope n d y - depthSlope n d y / depth n d y

/-- Variation of the centred slope and of its scalar prefactor. -/
def transportFactor (m : V n d) (y : ℝ) :=
  transportRate m y * (logSlope m y - meanSlope n d y) + (logCurve m y - meanCurve n d y)

/-- The derivative of the correction in the Fourier chart. -/
def transportSlope (m : V n d) (y : ℝ) :=
  kernel m y / depth n d y * profile m y * transportFactor m y

/-- The correction has zero mean. Thus the oracle projector annihilates it. -/
theorem transport_sum (n d : ℕ) [NeZero n] (y : ℝ) :
    ∑ m : V n d, transport m y = 0 := by
  simp only [transport,div_mul_eq_mul_div,← sum_div,kernel_tangent,zero_div]

/-- Multiplication by the shifted free energy recovers the tangent exactly
at every frequency. -/
theorem transport_mode (m : V n d) (y : ℝ) :
    (coupling n d y * energy m + depth n d y) * transport m y = tangent m y := by
  have hd := depth_pos n d y
  rw [transport,coupling,show y^2*depth n d y*energy m + depth n d y =
    (1+y^2*energy m)*depth n d y by ring,← mul_assoc,mul_assoc _ (depth n d y),
    mul_div_cancel₀ _ hd.ne',kernel_identity,one_mul]

/-- Derivative of the weight-to-depth ratio. -/
theorem kernel_ratio_deriv (m : V n d) (y : ℝ) :
    HasDerivAt (fun u => kernel m u / depth n d u)
      (kernel m y / depth n d y * (logSlope m y - depthSlope n d y / depth n d y)) y := by
  have hd := depth_pos n d y
  convert (kernel_deriv m y).div (depth_deriv n d y) hd.ne' using 1
  field_simp

/-- Differentiate the actual correction through the entire path. -/
theorem transport_deriv (m : V n d) (y : ℝ) :
    HasDerivAt (transport m) (transportSlope m y) y := by
  have h := (kernel_ratio_deriv m y).mul ((profile_deriv m y).mul
    ((logSlope_deriv m y).sub (meanSlope_deriv n d y)))
  convert h using 1
  · rfl
  unfold transportSlope transportFactor transportRate tangent
  simp only [Pi.mul_apply,Pi.sub_apply]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
