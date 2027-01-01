/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Phase
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.StateBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# First-order test state along the sweep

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

/-- The correction is purely imaginary in the phase-adjusted Fourier basis. -/
def shape (w : V n d) (q y : ℝ) :=
  ground w y - (Complex.I*(q:ℂ)⁻¹) • correction w y

/-- Time derivative of the corrected shape along the decreasing affine path. -/
def shapeRate (w : V n d) (q y : ℝ) :=
  (-(q⁻¹)) • groundSlope w y - (Complex.I*(q:ℂ)⁻¹) • ((-(q⁻¹)) • correctionSlope w y)

/-- The moving test state includes the exact ground-energy phase. -/
def trial (w : V n d) (Y q a t : ℝ) :=
  dynamical n d Y q a t • shape w q (coordinate Y q a t)

/-- Explicit time derivative of the test state. -/
def trialRate (w : V n d) (Y q a t : ℝ) :=
  dynamical n d Y q a t • shapeRate w q (coordinate Y q a t) +
    (dynamical n d Y q a t*((depth n d (coordinate Y q a t):ℂ)*Complex.I)) •
      shape w q (coordinate Y q a t)

/-- Chain rule for the corrected shape. -/
theorem shape_deriv (w : V n d) (Y q a t : ℝ) :
    HasDerivAt (fun u => shape w q (coordinate Y q a u))
      (shapeRate w q (coordinate Y q a t)) t := by
  have hx := coordinate_deriv Y q a t
  exact ((ground_deriv w _).scomp t hx).sub
    (((correction_deriv w _).scomp t hx).const_smul (Complex.I*(q:ℂ)⁻¹))

/-- Product rule for the moving state. -/
theorem trial_deriv (w : V n d) (Y q a t : ℝ) :
    HasDerivAt (trial w Y q a) (trialRate w Y q a t) t :=
  (dynamical_deriv n d Y q a t).smul (shape_deriv w Y q a t)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
