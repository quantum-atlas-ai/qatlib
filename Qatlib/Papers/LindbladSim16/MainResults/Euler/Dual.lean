/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Growth

@[expose] public section

/-!
# The dual Kraus map on unrestricted observables

Its norm is bounded by the norm of the rate matrix. The same bound
applies to the non-unital dual of the approximate simulation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m r : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J]

theorem column_action (K : J → Operator D) (X : Operator D) :
    ((1 : Matrix J J ℂ) ⊗ₖ X) * columns K = columns (fun j => X * K j) := by
  ext ⟨i,a⟩ b
  simp only [columns,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem dual_kraus (K : J → Operator D) (X : Operator D) :
    ∑ j, (K j)ᴴ * X * K j = (columns K)ᴴ * (((1 : Matrix J J ℂ) ⊗ₖ X) * columns K) := by
  rw [column_action]
  ext a b
  simp only [Matrix.mul_assoc,columns,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.sum_apply]

/-- The adjoint map has operator-norm growth at most the Gram norm. -/
theorem dual_bound (K : J → Operator D) (X : Operator D) :
    ‖∑ j, (K j)ᴴ * X * K j‖ ≤ ‖∑ j, (K j)ᴴ * K j‖ * ‖X‖ := by
  rw [dual_kraus,← columns_gram,Matrix.l2_opNorm_conjTranspose_mul_self]
  refine ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
    (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,l2_norm_kronecker]
  have h := mul_le_of_le_one_left (norm_nonneg X) (l2_norm_one_le (I := J))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

end Qatlib.Papers.LindbladSim16.MainResults.Euler
