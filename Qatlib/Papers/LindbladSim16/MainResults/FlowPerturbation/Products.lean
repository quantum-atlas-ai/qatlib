/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Iteration
import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.DiamondStabilization

@[expose] public section

/-!
# Trace and operator bounds for perturbing a Lindblad jump
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation

open Matrix hiding gram
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Collision

variable {D m r : ℕ} {t η : ℝ} (S T : Spec D m)

/-- Perturbing one jump gives a common bound for its rate
matrix and its completely positive gain map. -/
def term (A B : Operator D) := (‖A‖+‖B‖)*‖A-B‖

theorem rate (A B : Operator D) : ‖Aᴴ*A-Bᴴ*B‖ ≤ term A B := by
  have he : Aᴴ*A-Bᴴ*B = Aᴴ*(A-B)+(A-B)ᴴ*B := by
    rw [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose,term]
  ring

private theorem spread (A B : Operator D) (r : ℕ) :
    (A-B) ⊗ₖ (1 : Operator r) = A ⊗ₖ (1 : Operator r) - B ⊗ₖ (1 : Operator r) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]

theorem gain_term (A B : Operator D) (X : Joint D r) :
    ((A ⊗ₖ (1 : Operator r)) * X * (Aᴴ ⊗ₖ (1 : Operator r)) -
     (B ⊗ₖ (1 : Operator r)) * X * (Bᴴ ⊗ₖ (1 : Operator r))).traceNorm ≤
      term A B * X.traceNorm := by
  have he :
      (A ⊗ₖ (1 : Operator r)) * X * (Aᴴ ⊗ₖ (1 : Operator r)) -
        (B ⊗ₖ (1 : Operator r)) * X * (Bᴴ ⊗ₖ (1 : Operator r)) =
      ((A-B) ⊗ₖ (1 : Operator r)) * X * (Aᴴ ⊗ₖ (1 : Operator r)) +
        (B ⊗ₖ (1 : Operator r)) * X * ((A-B)ᴴ ⊗ₖ (1 : Operator r)) := by
    rw [conjTranspose_sub,spread,spread,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  refine (Matrix.traceNorm_add_le _ _).trans ((add_le_add
    ((right_bound _ _).trans (mul_le_mul_of_nonneg_left (left_bound _ _) (norm_nonneg _)))
    ((right_bound _ _).trans (mul_le_mul_of_nonneg_left (left_bound _ _)
      (norm_nonneg _)))).trans_eq ?_)
  unfold term
  ring

/-- Combined jump perturbation. -/
def jumps := ∑ j, term (S.jump j) (T.jump j)

theorem gram_error : ‖gram S.jump - gram T.jump‖ ≤ jumps S T := by
  rw [gram,gram,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => rate _ _)

theorem gain_error (X : Joint D r) :
    (tensorLeft (gain S.jump) X - tensorLeft (gain T.jump) X).traceNorm ≤
      jumps S T * X.traceNorm := by
  rw [gain_reference,gain_reference,←Finset.sum_sub_distrib,jumps,Finset.sum_mul]
  exact (diamond_traceNorm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => gain_term _ _ _)

theorem drift_error : ‖S.drift-T.drift‖ ≤ ‖S.ham-T.ham‖ + jumps S T / 2 := by
  have he : S.drift-T.drift = (-Complex.I) • (S.ham-T.ham) -
      (1/2:ℂ) • (gram S.jump-gram T.jump) := by
    rw [Spec.drift,Spec.drift,smul_sub,smul_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_neg,Complex.norm_I,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [gram_error S T]

end Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation
