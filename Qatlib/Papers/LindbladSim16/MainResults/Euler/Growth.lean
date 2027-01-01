/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Columns
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Size

@[expose] public section

/-!
# Kraus bounds with every finite reference

The growth factor of a non-trace-preserving step is controlled by its
Gram matrix, independently of the number of labels or reference dimension.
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

variable {J : Type} [Fintype J]

theorem kraus_reference (K : J → Operator D) (X : Joint D r) :
    tensorLeft (MatrixMap.of_kraus K K) X =
      ∑ j, (K j ⊗ₖ (1 : Operator r)) * X * (K j ⊗ₖ (1 : Operator r))ᴴ := by
  apply block_ext
  intro a b
  simp only [block_map,MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,block_right,block_left]

theorem gram_reference (K : J → Operator D) :
    ∑ j, (K j ⊗ₖ (1 : Operator r))ᴴ * (K j ⊗ₖ (1 : Operator r)) =
      (∑ j, (K j)ᴴ * K j) ⊗ₖ (1 : Operator r) := by
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  ext ⟨i,a⟩ ⟨k,b⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]

theorem kraus_control (K : J → Operator D) (X : Joint D r) :
    (tensorLeft (MatrixMap.of_kraus K K) X).traceNorm ≤
      ‖∑ j, (K j)ᴴ * K j‖ * X.traceNorm := by
  classical
  rw [kraus_reference]
  refine (kraus_bound (fun j => K j ⊗ₖ (1 : Operator r)) X).trans
    (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg _))
  rw [gram_reference,l2_norm_kronecker]
  exact mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le

namespace Spec

variable (S : Spec D m)

/-- A CP Euler step may increase the trace norm of a test matrix. -/
theorem step_bound {t : ℝ} (ht : 0 ≤ t) (X : Joint D r) :
    (tensorLeft (S.step t) X).traceNorm ≤ (1+(t*S.size)^2) * X.traceNorm := by
  refine (kraus_control (S.kraus t) X).trans
    (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg _))
  exact (norm_le_norm_sub_add _ (1 : Operator D)).trans
    ((add_le_add (S.defect_bound ht) l2_norm_one_le).trans_eq (add_comm _ _))

theorem step_diamond {t : ℝ} (ht : 0 ≤ t) :
    finiteDiamondNorm (S.step t) ≤ ENNReal.ofReal (1+(t*S.size)^2) :=
  (finiteDiamondNorm_le_iff_uniform _ _ _ _ (by positivity)).mpr
    fun _ X => S.step_bound ht X

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
