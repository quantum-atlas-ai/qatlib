/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DeferredRun
public import Qatlib.Papers.RepeatedLind23.MainResults.BathAccuracy

@[expose] public section

/-!
# Stability of the physical collision gates

Bound the effect of both preparation and evolution errors before composing
the register program. All estimates hold on arbitrary trace-class inputs
in the finite system.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Execution

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D : ℕ} {U V : Joint D}

theorem map_difference (U : Joint D) (B : Operator 2) (X Y : Operator D) :
    riStepMap U B X - riStepMap U B Y = riStepMap U B (X-Y) := by
  have hs : (X-Y) ⊗ₖ B = X ⊗ₖ B - Y ⊗ₖ B := by ext i j; simp [sub_mul]
  rw [riStepMap, riStepMap, riStepMap, hs, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.traceRight_sub]

theorem bath_difference (U : Joint D) (p q : ℝ) (X : Operator D) :
    riStepMap U (Thermal.state p) X - riStepMap U (Thermal.state q) X =
      ((p-q : ℝ) : ℂ) • (riStepMap U (Thermal.state 1) X - riStepMap U (Thermal.state 0) X) := by
  have hs (a b : ℝ) : riStepMap U (Thermal.state a) X - riStepMap U (Thermal.state b) X =
      riStepMap U (Thermal.state a - Thermal.state b) X := by
    have he : X ⊗ₖ (Thermal.state a - Thermal.state b) =
        X ⊗ₖ Thermal.state a - X ⊗ₖ Thermal.state b := by ext i j; simp [mul_sub]
    rw [riStepMap, riStepMap, riStepMap, he, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.traceRight_sub]
  rw [hs, hs 1 0, Preparation.state_difference p q, riStepMap, Matrix.kronecker_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.traceRight_smul]
  rfl

theorem bath_error (hu : U ∈ Matrix.unitaryGroup _ ℂ) (p q : ℝ) (X : Operator D) :
    (riStepMap U (Thermal.state p) X - riStepMap U (Thermal.state q) X).traceNorm ≤
      2 * |p-q| * X.traceNorm := by
  rw [bath_difference, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h₁ := Collision.map_le ⟨U,hu⟩ (Thermal.state_density zero_le_one le_rfl) X
  have h₀ := Collision.map_le ⟨U,hu⟩ (Thermal.state_density le_rfl zero_le_one) X
  refine (mul_le_mul_of_nonneg_left ((Collision.triangle _ _).trans (add_le_add h₁ h₀))
    (abs_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem conjugation_error (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hv : V ∈ Matrix.unitaryGroup _ ℂ) (X : Joint D) :
    (U * X * Uᴴ - V * X * Vᴴ).traceNorm ≤ 2 * ‖U-V‖ * X.traceNorm := by
  have h₁ : ((U-V) * X * Uᴴ).traceNorm ≤ ‖U-V‖ * X.traceNorm := by
    refine (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (Matrix.traceNorm_nonneg _) (l2_norm_unitary_le_one hu)).trans
      (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
  have h₂ : (V * X * (U-V)ᴴ).traceNorm ≤ X.traceNorm * ‖U-V‖ := by
    refine (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      (mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) (l2_norm_unitary_le_one hv))) (norm_nonneg _)
  rw [show U * X * Uᴴ - V * X * Vᴴ = (U-V) * X * Uᴴ + V * X * (U-V)ᴴ by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]; abel]
  exact (Matrix.traceNorm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

theorem pulse_error (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : V ∈ Matrix.unitaryGroup _ ℂ)
    {B : Operator 2} (hb : IsDensityOperator B) (X : Operator D) :
    (riStepMap U B X - riStepMap V B X).traceNorm ≤ 2 * ‖U-V‖ * X.traceNorm := by
  rw [riStepMap, riStepMap, ← Matrix.traceRight_sub]
  exact (Collision.discard_le _).trans ((conjugation_error hu hv _).trans
    (mul_le_mul_of_nonneg_left (Collision.append_le hb X) (by positivity)))

theorem step_error (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : V ∈ Matrix.unitaryGroup _ ℂ)
    {p q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (X : Operator D) :
    (riStepMap U (Thermal.state p) X - riStepMap V (Thermal.state q) X).traceNorm ≤
    (2 * |p-q| + 2 * ‖U-V‖) * X.traceNorm := by
  rw [← sub_add_sub_cancel _ (riStepMap U (Thermal.state q) X) _, add_mul]
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add (bath_error hu _ _ _)
    (pulse_error hu hv (Thermal.state_density hq.1 hq.2) X))

end Qatlib.Papers.RepeatedLind23.MainResults.Execution
