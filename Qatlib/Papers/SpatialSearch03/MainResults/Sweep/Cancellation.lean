/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Trial
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Residual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Cancellation of the first-order error in the original Hamiltonian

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

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge

/-- The Hamiltonian acting on the correction exactly cancels the order
1/q change in the ground state. -/
theorem cancel_first (w : V n d) (q y : ℝ) (z : ℂ) :
    Complex.I • (H (coupling n d y) w *ᵥ (z • shape w q y)) +
      (z • shapeRate w q y + (z*((depth n d y:ℂ)*Complex.I)) • shape w q y) =
      (z*Complex.I*((q:ℂ)⁻¹)^2) • correctionSlope w y := by
  rw [shape,shapeRate,mulVec_smul,mulVec_sub,mulVec_smul,ground_equation,correction_equation]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,Complex.real_smul,
    Complex.ofReal_neg,Complex.ofReal_inv]
  linear_combination -(z*(q:ℂ)⁻¹*groundSlope w y i) * Complex.I_sq

/-- The exact equation leaves only the derivative of the correction,
multiplied by a coefficient of modulus 1/q². -/
theorem trial_residual (w : V n d) (Y q a t : ℝ) :
    Complex.I • (H (coupling n d (coordinate Y q a t)) w *ᵥ trial w Y q a t) +
      trialRate w Y q a t =
      (dynamical n d Y q a t*Complex.I*((q:ℂ)⁻¹)^2) •
        correctionSlope w (coordinate Y q a t) :=
  cancel_first w _ _ _

/-- Dimension-only control of the residual along the nonnegative path. -/
theorem trial_residual_bound (w : V n d) {Y q a t : ℝ} (hy : 0 ≤ coordinate Y q a t) :
    ‖toEuclidean_fromVec (Complex.I •
      (H (coupling n d (coordinate Y q a t)) w *ᵥ trial w Y q a t) + trialRate w Y q a t)‖ ≤
      pathBound d / q^2 := by
  rw [trial_residual,state_smul,norm_mul,norm_mul,dynamical_norm,Complex.norm_I,
    norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,one_mul,one_mul,
    mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (correctionSlope_norm w hy) (sq_nonneg _)

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
