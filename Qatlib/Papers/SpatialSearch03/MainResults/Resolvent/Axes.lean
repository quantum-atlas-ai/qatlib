/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Turning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The normalized cosine and sine components of the walk

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Twice the cosine of the ith angular coordinate. -/
def cosinePair (i : Fin d) (z : Torus d) : ℝ := 2 * (z i : ℂ).re

/-- Twice the sine of the ith angular coordinate. -/
def sinePair (i : Fin d) (z : Torus d) : ℝ := 2 * (z i : ℂ).im

/-- The two coordinates on each circle have constant squared radius. -/
theorem pair_radius (i : Fin d) (z : Torus d) :
    cosinePair i z ^ 2 + sinePair i z ^ 2 = 4 := by
  have h := Complex.sq_norm_sub_sq_re (z i : ℂ)
  rw [Circle.norm_coe] at h
  unfold cosinePair sinePair
  linarith

/-- The cosine observable is continuous on the product torus. -/
theorem cosinePair_continuous (i : Fin d) : Continuous (cosinePair i) := by
  unfold cosinePair
  fun_prop

/-- The sine observable is continuous on the product torus. -/
theorem sinePair_continuous (i : Fin d) : Continuous (sinePair i) := by
  unfold sinePair
  fun_prop

/-- The derivative of the cosine component is minus the sine component. -/
theorem cosinePair_derivative (i : Fin d) :
    AlongAxis i (cosinePair i) (fun z => -sinePair i z) := by
  intro z t
  simp only [cosinePair,sinePair,Pi.mul_apply,turn,Pi.mulSingle_eq_same,
    Circle.coe_mul,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  convert (((Real.hasDerivAt_cos t).mul_const (z i : ℂ).re).sub
    ((Real.hasDerivAt_sin t).mul_const (z i : ℂ).im)).const_mul 2 using 1
  ring

/-- The derivative of the sine component is the cosine component. -/
theorem sinePair_derivative (i : Fin d) :
    AlongAxis i (sinePair i) (cosinePair i) := by
  intro z t
  simp only [cosinePair,sinePair,Pi.mul_apply,turn,Pi.mulSingle_eq_same,
    Circle.coe_mul,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  convert (((Real.hasDerivAt_cos t).mul_const (z i : ℂ).im).add
    ((Real.hasDerivAt_sin t).mul_const (z i : ℂ).re)).const_mul 2 using 1
  ring

/-- Rotating a distinct axis leaves a cosine observable unchanged. -/
theorem cosinePair_fixed {i j : Fin d} (h : j ≠ i) (z : Torus d) (t : ℝ) :
    cosinePair j (turn i t * z) = cosinePair j z := by
  simp only [cosinePair,Pi.mul_apply,turn,Pi.mulSingle_eq_of_ne h,one_mul]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
