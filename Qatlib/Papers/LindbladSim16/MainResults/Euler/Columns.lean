/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Reference
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalIsometry

@[expose] public section

/-!
# Trace bounds for nonisometric Kraus columns

The column matrix need not be an isometry. A trace-norm witness and a
cyclic trace move the rectangular factors into the same square matrix.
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

open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {I J H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype H] [di : DecidableEq H]

/-- A rectangular sandwich may have distinct left and right factors.
This inequality uses the spectral norms of the factors. -/
theorem rectangular (A B : Matrix H I ℂ) (X : Matrix I I ℂ) :
    (A * X * Bᴴ).traceNorm ≤ ‖B‖ * ‖A‖ * X.traceNorm := by
  cases Subsingleton.elim di (Classical.decEq H)
  classical
  obtain ⟨U,hu⟩ := (Matrix.traceNorm_eq_max_re_tr_U (A * X * Bᴴ)).1
  rw [← hu,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc Bᴴ U.val A]
  refine (Complex.re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
    ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg X))))
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg A))
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_right (norm_nonneg B) (l2_norm_unitary_le_one U.property)

/-- The column stacking of the Kraus family, with the outcome first. -/
def columns (K : J → Matrix I I ℂ) : Matrix (J × I) I ℂ :=
  fun i j => K i.1 i.2 j

omit [DecidableEq I] [DecidableEq J] in
theorem columns_gram (K : J → Matrix I I ℂ) :
    (columns K)ᴴ * columns K = ∑ j, (K j)ᴴ * K j := by
  ext i j
  simp only [columns,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.sum_apply]

omit [DecidableEq I] [DecidableEq J] in
theorem columns_reduce (K : J → Matrix I I ℂ) (X : Matrix I I ℂ) :
    (columns K * X * (columns K)ᴴ).traceLeft = ∑ j, K j * X * (K j)ᴴ := by
  ext i j
  simp only [columns,Matrix.traceLeft,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.sum_apply]

/-- Uniform trace bound for a completely positive sum, including
families whose Gram matrix differs from the identity. -/
theorem kraus_bound (K : J → Matrix I I ℂ) (X : Matrix I I ℂ) :
    (∑ j, K j * X * (K j)ᴴ).traceNorm ≤ ‖∑ j, (K j)ᴴ * K j‖ * X.traceNorm := by
  rw [← columns_reduce,← columns_gram,Matrix.l2_opNorm_conjTranspose_mul_self]
  exact (trace_left _).trans (rectangular _ _ _)

end Qatlib.Papers.LindbladSim16.MainResults.Euler
