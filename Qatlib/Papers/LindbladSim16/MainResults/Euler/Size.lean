/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Rates and the trace defect of the no-jump branch

The bounds use the original operator list. No commutation of the rate
matrix with the Hamiltonian is necessary.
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


namespace Spec

variable {D m : ℕ} (S : Spec D m)

/-- Sum of squared jump norms, the dissipative term in the input size. -/
def rate : ℝ := ∑ j, ‖S.jump j‖^2

theorem rate_nonneg : 0 ≤ S.rate := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem size_eq : S.size = ‖S.ham‖ + S.rate := rfl

theorem size_nonneg : 0 ≤ S.size := add_nonneg (norm_nonneg _) S.rate_nonneg

theorem gram_norm : ‖gram S.jump‖ ≤ S.rate := by
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => (Matrix.l2_opNorm_conjTranspose_mul_self _).le.trans_eq
    (sq ‖S.jump j‖).symm

/-- Separate the half rate from the drift estimate. -/
theorem drift_bound : ‖S.drift‖ + S.rate / 2 ≤ S.size := by
  rw [size_eq,drift]
  refine le_trans (add_le_add_left (norm_sub_le _ _) _) ?_
  rw [norm_smul,norm_smul,norm_neg,Complex.norm_I,norm_div,norm_one,Complex.norm_ofNat]
  linarith [S.gram_norm]

theorem drift_le : ‖S.drift‖ ≤ S.size :=
  (le_add_of_nonneg_right (div_nonneg S.rate_nonneg zero_le_two)).trans S.drift_bound

/-- Eqs. (39)–(41) with a bound valid even in the noncommutative case. -/
theorem defect_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖(∑ j, (S.kraus t j)ᴴ * S.kraus t j) - 1‖ ≤ (t*S.size)^2 := by
  rw [step_gram S ht,add_sub_cancel_left,norm_smul,norm_pow,Complex.norm_of_nonneg ht,
    Matrix.l2_opNorm_conjTranspose_mul_self,mul_pow,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) S.drift_le _) (sq_nonneg _)

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
