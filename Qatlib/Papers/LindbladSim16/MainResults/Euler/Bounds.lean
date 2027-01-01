/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Reference
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Size
import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.DiamondStabilization

@[expose] public section

/-!
# Uniform trace-norm bounds on the extended generator

The norm of a commutator contributes a factor of two, as does the
jump rate. The estimates include every finite reference system.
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

theorem left_bound (A : Operator D) (X : Joint D r) :
    ((A ⊗ₖ (1 : Operator r)) * X).traceNorm ≤ ‖A‖ * X.traceNorm := by
  refine (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (Matrix.traceNorm_nonneg _))
  rw [l2_norm_kronecker]
  exact mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le

theorem right_bound (A : Operator D) (X : Joint D r) :
    (X * (Aᴴ ⊗ₖ (1 : Operator r))).traceNorm ≤ ‖A‖ * X.traceNorm := by
  refine (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _).trans ?_
  rw [mul_comm _ X.traceNorm,l2_norm_kronecker,Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le) (Matrix.traceNorm_nonneg _)

theorem sandwich_bound (A : Operator D) (X : Joint D r) :
    ((A ⊗ₖ (1 : Operator r)) * X * (Aᴴ ⊗ₖ (1 : Operator r))).traceNorm ≤
      ‖A‖^2 * X.traceNorm := by
  rw [sq,mul_assoc ‖A‖]
  exact (right_bound A ((A ⊗ₖ (1 : Operator r)) * X)).trans (mul_le_mul_of_nonneg_left (left_bound A X) (norm_nonneg _))

namespace Spec

variable (S : Spec D m)

theorem gain_bound (X : Joint D r) :
    (tensorLeft (gain S.jump) X).traceNorm ≤ S.rate * X.traceNorm := by
  rw [gain_reference,rate,Finset.sum_mul]
  exact (diamond_traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => sandwich_bound _ _)

theorem generator_raw (X : Joint D r) :
    (tensorLeft S.generator X).traceNorm ≤ (2 * ‖S.drift‖ + S.rate) * X.traceNorm := by
  rw [generator_reference,add_mul,two_mul,add_mul]
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add
    ((Matrix.traceNorm_add_le _ _).trans (add_le_add (left_bound _ _) (right_bound _ _)))
    (S.gain_bound X))

theorem generator_bound (X : Joint D r) :
    (tensorLeft S.generator X).traceNorm ≤ 2*S.size * X.traceNorm :=
  (S.generator_raw X).trans (mul_le_mul_of_nonneg_right (by linarith [S.drift_bound])
    (Matrix.traceNorm_nonneg _))

/-- Corrected Eq. (32) for an arbitrary input list, in full diamond norm. -/
theorem generator_diamond :
    finiteDiamondNorm S.generator ≤ ENNReal.ofReal (2*S.size) :=
  (finiteDiamondNorm_le_iff_uniform _ _ _ _ (mul_nonneg zero_le_two S.size_nonneg)).mpr
    fun _ X => S.generator_bound X

theorem quadratic_bound (X : Joint D r) :
    (S.quadratic X).traceNorm ≤ ‖S.drift‖^2 * X.traceNorm := sandwich_bound _ _

/-- The claim of Eq. (43) in full diamond norm. -/
theorem linear_diamond {t : ℝ} (ht : 0 ≤ t) :
    finiteDiamondNorm (S.step t - (LinearMap.id + (t : ℂ) • S.generator)) ≤
      ENNReal.ofReal ((t*S.size)^2) := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (sq_nonneg _)).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub,step_reference S ht,diamond_tensorLeft_add,tensorLeft_smul]
  change (X + (t : ℂ) • tensorLeft S.generator X +
    (t : ℂ)^2 • S.quadratic X - (X + (t : ℂ) • tensorLeft S.generator X)).traceNorm ≤ _
  rw [add_sub_cancel_left,Matrix.traceNorm_smul,norm_pow,Complex.norm_of_nonneg ht,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((S.quadratic_bound X).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) S.drift_le _) (Matrix.traceNorm_nonneg _))) (sq_nonneg _)

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
