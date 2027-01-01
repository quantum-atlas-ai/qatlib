/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Input
import Mathlib.Tactic.Module

@[expose] public section

/-!
# One short step in the original Kraus labels

The rate operator appears on both sides of the Hamiltonian when expanding
the Gram matrix. The resulting commutator need not vanish.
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

/-- The coefficient of the time step in the no-jump Kraus operator. -/
def drift : Operator D := (-Complex.I) • S.ham - (1/2 : ℂ) • gram S.jump

theorem drift_adjoint :
    S.driftᴴ = Complex.I • S.ham - (1/2 : ℂ) • gram S.jump := by
  simp [drift,gram,Matrix.conjTranspose_sum,S.hermitian.eq]

theorem drift_cancel : S.driftᴴ + S.drift = -gram S.jump := by
  rw [drift_adjoint,drift]
  module

/-- Expansion of Eq. (4) on every matrix in the supplied representation. -/
theorem generator_apply (X : Operator D) :
    S.generator X = S.drift * X + X * S.driftᴴ + gain S.jump X := by
  change lindbladApply S.model X = _
  rw [drift_adjoint,drift,← S.gram_model,← S.gain_model,gain_apply]
  change lindbladApply S.model X =
    ((-Complex.I) • S.model.ham - (1/2 : ℂ) • gram S.model.jumps) * X +
    X * (Complex.I • S.model.ham - (1/2 : ℂ) • gram S.model.jumps) + _
  simp only [gram,lindbladApply,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib,smul_add,Finset.sum_add_distrib,
    ← Finset.smul_sum,Matrix.mul_assoc]
  module

/-- The prescribed m + 1 Kraus operators in Eq. (37). -/
def kraus (t : ℝ) : Option (Fin m) → Operator D
  | none => 1 + (t : ℂ) • S.drift
  | some j => (Real.sqrt t : ℂ) • S.jump j

/-- The completely positive step in Eq. (36). -/
def step (t : ℝ) : Module.End ℂ (Operator D) := MatrixMap.of_kraus (S.kraus t) (S.kraus t)

theorem step_cp (t : ℝ) : MatrixMap.IsCompletelyPositive (S.step t) :=
  MatrixMap.of_kraus_CP _

theorem step_apply (t : ℝ) (X : Operator D) :
    S.step t X = ∑ j, S.kraus t j * X * (S.kraus t j)ᴴ := by
  simp only [step,MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]

private theorem roots {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt ht

/-- Exact quadratic remainder of the completely positive Euler approximation. -/
theorem step_expansion {t : ℝ} (ht : 0 ≤ t) (X : Operator D) :
    S.step t X = X + (t : ℂ) • S.generator X +
      (t : ℂ)^2 • (S.drift * X * S.driftᴴ) := by
  rw [step_apply,Fintype.sum_option,generator_apply,gain_apply]
  simp only [kraus,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,smul_add,smul_smul,roots ht,← Finset.smul_sum]
  module

/-- Correct trace defect for Eq. (38), without assuming commuting inputs. -/
theorem step_gram {t : ℝ} (ht : 0 ≤ t) :
    ∑ a, (S.kraus t a)ᴴ * S.kraus t a = 1 + (t : ℂ)^2 • (S.driftᴴ * S.drift) := by
  rw [Fintype.sum_option]
  simp only [kraus,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,smul_add,smul_smul,roots ht,← Finset.smul_sum]
  have hg : ∑ j, (S.jump j)ᴴ * S.jump j = -(S.driftᴴ + S.drift) :=
    by rw [S.drift_cancel,neg_neg]; rfl
  rw [hg]
  module

/-- The cross term lost in the simplified right side of Eq. (38). -/
theorem drift_gram :
    S.driftᴴ * S.drift = S.ham ^ 2 + (1/4 : ℂ) • (gram S.jump)^2 +
      (Complex.I / 2) • (gram S.jump * S.ham - S.ham * gram S.jump) := by
  rw [drift_adjoint,drift]
  simp only [sq,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
  simp only [smul_sub,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  module

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
