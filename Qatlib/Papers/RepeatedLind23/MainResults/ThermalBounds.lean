/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalRemainder

@[expose] public section

/-!
# Trace-norm constants of the one-bath expansion

The mismatch term is charged with the absolute value of `τ²g²−τ`.
It vanishes exactly in the limiting scaling.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D : ℕ}

theorem generator_sub (H V X Y : Operator D) (p : ℝ) :
    generator H V p (X - Y) = generator H V p X - generator H V p Y := by
  have hs : (X - Y) ⊗ₖ state p = X ⊗ₖ state p - Y ⊗ₖ state p := by
    ext i j
    simp [sub_mul]
  simp only [generator, drift, noise, RIBudgets.commutator, hs, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.traceRight_sub, smul_sub]
  abel

theorem drift_le (H X : Operator D) :
    (drift H X).traceNorm ≤ 2 * ‖H‖ * X.traceNorm := by
  rw [drift, Matrix.traceNorm_smul, norm_neg, Complex.norm_I, one_mul]
  exact bracket_le H X

theorem curvature_le (H X : Operator D) :
    (curvature H X).traceNorm ≤ 2 * ‖H‖ ^ 2 * X.traceNorm := by
  rw [curvature, Matrix.traceNorm_smul]
  norm_num
  refine (mul_le_mul_of_nonneg_left ((bracket_le H _).trans
    (mul_le_mul_of_nonneg_left (bracket_le H X) (by positivity))) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem noise_le (V X : Operator D) {p : ℝ} (hb : IsDensityOperator (state p)) :
    (noise V p X).traceNorm ≤ 2 * ‖interaction V‖ ^ 2 * X.traceNorm := by
  rw [noise, Matrix.traceNorm_smul]
  norm_num
  have h₁ := (bracket_le (interaction V) _).trans
    (mul_le_mul_of_nonneg_left (append_le hb X) (by positivity))
  have h₂ := (bracket_le (interaction V) _).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  refine (mul_le_mul_of_nonneg_left ((discard_le _).trans h₂) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem generator_le (H V X : Operator D) {p : ℝ} (hb : IsDensityOperator (state p)) :
    (generator H V p X).traceNorm ≤ (2 * ‖H‖ + 2 * ‖interaction V‖ ^ 2) * X.traceNorm := by
  rw [generator, add_mul]
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add (drift_le _ _) (noise_le _ _ hb))

theorem mismatch (H V X : Operator D) (ω g τ : ℝ) {p : ℝ} (hb : IsDensityOperator (state p)) :
    (secondStep (joint H V ω g) (state p) τ X -
        (X + (τ : ℂ) • generator H V p X)).traceNorm ≤
      (τ ^ 2 * (2 * ‖H‖ ^ 2) + |τ ^ 2 * g ^ 2 - τ| * (2 * ‖interaction V‖ ^ 2)) *
        X.traceNorm := by
  rw [second_general, generator]
  have he : ∀ A B C : Operator D, X + (τ : ℂ) • A + (τ : ℂ) ^ 2 • B +
      ((τ : ℂ) ^ 2 * (g : ℂ) ^ 2) • C - (X + (τ : ℂ) • (A + C)) =
      ((τ ^ 2 : ℝ) : ℂ) • B + ((τ ^ 2 * g ^ 2 - τ : ℝ) : ℂ) • C := by
    intro A B C
    push_cast
    module
  rw [he, add_mul, mul_assoc, mul_assoc |τ ^ 2 * g ^ 2 - τ|]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (curvature_le H X) (sq_nonneg τ)
  · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (noise_le V X hb) (abs_nonneg _)

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
