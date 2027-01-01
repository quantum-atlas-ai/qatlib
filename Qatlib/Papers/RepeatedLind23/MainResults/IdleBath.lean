/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SpinPulse

@[expose] public section

/-!
# A nonzero interaction with no coupling mismatch

Take the system coupling matrix to be the identity. The joint generator
commutes with every system input tensored with the maximally mixed bath.
This limits a universal reading of the last paragraph of Appendix A.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

theorem stationary_step {D : ℕ} {H : Thermal.Joint D} (hh : H.IsHermitian)
    {B : Operator 2} (hb : B.trace = 1) (τ : ℝ) (X : Operator D)
    (hc : commutator H (X ⊗ₖ B) = 0) : riStepFromHamiltonian H B τ X = X := by
  let A := Collision.exponent H τ
  have he : Commute A (X ⊗ₖ B) := by
    rw [RIBudgets.commutator, sub_eq_zero] at hc
    unfold Commute SemiconjBy A Collision.exponent
    rw [Matrix.smul_mul, Matrix.mul_smul, hc]
  have hs : Aᴴ = -A := Collision.exponent_skew hh τ
  change (NormedSpace.exp A * (X ⊗ₖ B) * (NormedSpace.exp A)ᴴ).traceRight = X
  rw [he.exp_left.eq, Matrix.mul_assoc, ← Matrix.exp_conjTranspose, hs,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, Matrix.mul_one, Thermal.discard, hb, one_smul]

/-- The full RI map is the identity for every coupling and time. -/
theorem idle (τ g : ℝ) (X : Operator 2) :
    riStepFromHamiltonian (Thermal.joint 0 (1 : Operator 2) 0 g) hot τ X = X := by
  refine stationary_step (Thermal.joint_hermitian Matrix.isHermitian_zero _ _ _)
    hot_density.2 τ X ?_
  rw [Thermal.joint, zero_free, zero_add]
  simp only [RIBudgets.commutator, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  have h := (zero_commutators X).2.1
  unfold RIBudgets.commutator at h
  rw [h, smul_zero]

/-- The discrepancy in Eq. (A9) is zero even away from limiting coupling. -/
theorem idle_distance (τ g : ℝ) :
    distance hot τ (Thermal.limiting 0 (1 : Operator 2) 0 τ)
      (Thermal.joint 0 (1 : Operator 2) 0 g) = 0 := by
  unfold distance Thermal.limiting
  apply le_antisymm
  · apply Collision.induced_le
    intro X _
    simp only [idle, sub_self, Matrix.traceNorm_zero, le_refl]
  · have h := test_distance hot_density τ
      (Thermal.joint_hermitian (H := (0 : Operator 2)) Matrix.isHermitian_zero 1 0
        (Real.sqrt τ)⁻¹)
      (Thermal.joint_hermitian Matrix.isHermitian_zero 1 0 g)
      (X := 0) (by simp)
    exact (Matrix.traceNorm_nonneg _).trans h

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
