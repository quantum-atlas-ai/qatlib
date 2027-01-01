/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.AppendixSplit
public import Qatlib.Papers.RepeatedLind23.MainResults.CentredStep

@[expose] public section

/-!
# Signed difference of two collision maps

The map difference and the tail difference use the same orientation.
Both mixed brackets are retained before taking a trace norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Centred
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

variable {D : ℕ}

/-- The sum of both orders of the reduced mixed commutator. -/
def cross (A J : Joint D) (B : Operator 2) (X : Operator D) :=
  (commutator A (commutator J (X ⊗ₖ B))).traceRight +
  (commutator J (commutator A (X ⊗ₖ B))).traceRight

/-- The portion of a physical channel of degree at least three at fixed coupling. -/
def higher (M : Joint D) (B : Operator 2) (τ : ℝ) (X : Operator D) :=
  riStepFromHamiltonian M B τ X - secondStep M B τ X

/-- Reduced second-order difference at two arbitrary real couplings. -/
theorem signed_second (H X : Operator D) (E : Operator 2) {J : Joint D} {B : Operator 2}
    (hc : CentredAt J B) (hb : IsDensityOperator B) (s g τ : ℝ) :
    secondStep (joint H E J s) B τ X - secondStep (joint H E J g) B τ X =
      ((τ ^ 2 * (g-s) / 2 : ℝ) : ℂ) • cross (free H E) J B X +
      ((τ ^ 2 * (s ^ 2 - g ^ 2) : ℝ) : ℂ) • noise J B X := by
  rw [secondStep, secondStep, first H X E hc hb, first H X E hc hb]
  simp only [joint, Thermal.bracket_sum, Thermal.bracket_image, Matrix.traceRight_add,
    Matrix.traceRight_smul, cross, noise]
  push_cast
  module

/-- Eq. (A10) with the signs fixed by the orientation in Eq. (A9). -/
theorem signed_difference (H X : Operator D) (E : Operator 2) {J : Joint D} {B : Operator 2}
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g : ℝ) {τ : ℝ} (ht : 0 < τ) :
    let A := limiting H E J τ
    let C := joint H E J g
    riStepFromHamiltonian A B τ X - riStepFromHamiltonian C B τ X =
      higher A B τ X - higher C B τ X +
      (((τ ^ 2 * g - τ * Real.sqrt τ) / 2 : ℝ) : ℂ) • cross (free H E) J B X +
      ((τ - τ ^ 2 * g ^ 2 : ℝ) : ℂ) • noise J B X := by
  intro A C
  have h₁ : τ ^ 2 * ((Real.sqrt τ)⁻¹ ^ 2 - g ^ 2) = τ - τ ^ 2 * g ^ 2 := by
    rw [mul_sub, inv_pow, Real.sq_sqrt ht.le]
    field_simp
  have h₂ : τ ^ 2 * (g - (Real.sqrt τ)⁻¹) = τ ^ 2 * g - τ * Real.sqrt τ := by
    rw [mul_sub, sq, mul_assoc τ τ (Real.sqrt τ)⁻¹, ← div_eq_mul_inv, Real.div_sqrt]
  have h := signed_second H X E hc hb (Real.sqrt τ)⁻¹ g τ
  rw [h₁, h₂] at h
  unfold higher A C limiting
  rw [add_assoc, h.symm]
  abel

theorem cross_bound (A J : Joint D) {B : Operator 2} (hb : IsDensityOperator B)
    (X : Operator D) :
    (cross A J B X).traceNorm ≤ 8 * ‖A‖ * ‖J‖ * X.traceNorm := by
  have h (P Q : Joint D) :=
    (discard_le _).trans ((bracket_le P (commutator Q (X ⊗ₖ B))).trans
      (mul_le_mul_of_nonneg_left ((bracket_le Q (X ⊗ₖ B)).trans
        (mul_le_mul_of_nonneg_left (append_le hb X) (by positivity))) (by positivity)))
  refine (Matrix.traceNorm_add_le _ _).trans ((add_le_add (h A J) (h J A)).trans ?_)
  exact le_of_eq (by ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
