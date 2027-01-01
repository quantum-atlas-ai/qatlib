/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionIntegral
import Qatlib.Papers.Dissipative15.Truncation

@[expose] public section

/-!
# Control in the induced Schatten one-norm of Eq. (16)

First bound the generator on the entire unit ball using the public
dissipative estimate, then recover the exact induced-norm inequality.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Collision

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Papers.Dissipative15.Truncation

variable {D : ℕ}

theorem generator_le (G : GKSL D) (X : Operator D) :
    (lindbladMap G X).traceNorm ≤
      (2 * ‖G.ham‖ + ∑ j, 2 * ‖G.jumps j‖ ^ 2) * X.traceNorm := by
  have h : lindbladMap G X = (-Complex.I) • (commutator G.ham X) +
      dissipativeGenerator (fun _ => 1) G.jumps X := by
    change lindbladApply G X = _
    simp only [lindbladApply, RIBudgets.commutator, dissipativeGenerator, lindbladTerm,
      Complex.ofReal_one, one_smul, Matrix.mul_assoc]
  rw [h, add_mul]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.traceNorm_smul, norm_neg, Complex.norm_I, one_mul]
    exact bracket_le G.ham X
  · simpa only [abs_one, mul_one] using
      dissipative_generator_trace_norm_le (fun _ => 1) G.jumps X

theorem generator_test_le (G : GKSL D) {X : Operator D} (hX : X.traceNorm ≤ 1) :
    (lindbladMap G X).traceNorm ≤ lindbladOneNorm G := by
  unfold lindbladOneNorm
  refine le_induced (f := lindbladMap G) (c := 2 * ‖G.ham‖ + ∑ j, 2 * ‖G.jumps j‖ ^ 2) ?_ hX
  intro Y hY
  exact (generator_le G Y).trans (mul_le_of_le_one_right (by positivity) hY)

theorem generator_nonneg (G : GKSL D) : 0 ≤ lindbladOneNorm G :=
  (Matrix.traceNorm_nonneg _).trans
    (generator_test_le G (X := 0) (by rw [Matrix.traceNorm_zero]; exact zero_le_one))

theorem generator_bound (G : GKSL D) (X : Operator D) :
    (lindbladMap G X).traceNorm ≤ lindbladOneNorm G * X.traceNorm := by
  by_cases hx : X = 0
  · simp [hx]
  have hp : 0 < X.traceNorm :=
    lt_of_le_of_ne (Matrix.traceNorm_nonneg _) (fun h => hx ((Matrix.traceNorm_zero_iff X).mp h.symm))
  have he : ((X.traceNorm : ℂ)⁻¹ • X).traceNorm ≤ 1 := by
    rw [Matrix.traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']
  have h := generator_test_le G he
  rw [map_smul, Matrix.traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, inv_mul_eq_div] at h
  exact (div_le_iff₀ hp).mp h

/-- An explicit upper bound in terms of the given GKSL representation. -/
theorem generator_norm_le (G : GKSL D) :
    lindbladOneNorm G ≤ 2 * ‖G.ham‖ + ∑ j, 2 * ‖G.jumps j‖ ^ 2 := by
  unfold lindbladOneNorm
  refine induced_le ?_
  intro X hX
  exact (generator_le G X).trans (mul_le_of_le_one_right (by positivity) hX)

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
