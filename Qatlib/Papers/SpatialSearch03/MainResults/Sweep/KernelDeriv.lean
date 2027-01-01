/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Analytic derivatives of the resolvent coefficients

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

/-- Logarithmic derivative of a Fourier weight. -/
def logSlope (m : V n d) (y : ℝ) := -2*y*energy m*kernel m y

/-- Derivative of the logarithmic slope. -/
def logCurve (m : V n d) (y : ℝ) := -2*energy m*kernel m y + logSlope m y ^ 2

/-- Derivative of the mean resolvent weight. -/
def depthSlope (n d : ℕ) [NeZero n] (y : ℝ) :=
  (∑ m : V n d, kernel m y * logSlope m y) / (n:ℝ)^d

omit [NeZero n] in
/-- The real parameter introduces no poles. -/
theorem kernel_deriv (m : V n d) (y : ℝ) :
    HasDerivAt (kernel m) (kernel m y * logSlope m y) y := by
  have h := (((hasDerivAt_id' y).fun_pow 2).mul_const (energy m)).const_add 1
  convert h.inv (denominator_pos m y).ne' using 1
  · rfl
  simp only [kernel,logSlope,Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
  have hp := denominator_pos m y
  field_simp

omit [NeZero n] in
/-- The second logarithmic derivative follows from the product rule. -/
theorem logSlope_deriv (m : V n d) (y : ℝ) :
    HasDerivAt (logSlope m) (logCurve m y) y := by
  have h := (((hasDerivAt_id' y).const_mul (-2)).mul_const (energy m)).mul (kernel_deriv m y)
  convert h using 1
  · rfl
  unfold logCurve logSlope
  ring

/-- Differentiation commutes with the finite mean defining the ground energy. -/
theorem depth_deriv (n d : ℕ) [NeZero n] (y : ℝ) :
    HasDerivAt (depth n d) (depthSlope n d y) y :=
  (HasDerivAt.fun_sum (u:=univ) (fun (m : V n d) _ => kernel_deriv m y)).div_const _

/-- Continuity of the positive ground depth. -/
theorem depth_continuous (n d : ℕ) [NeZero n] : Continuous (depth n d) :=
  continuous_iff_continuousAt.mpr fun _ => (depth_deriv n d _).continuousAt

/-- Continuity of the physical hopping rate on the whole real line. -/
theorem coupling_continuous (n d : ℕ) [NeZero n] : Continuous (coupling n d) :=
  (continuous_id'.pow 2).mul (depth_continuous n d)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
