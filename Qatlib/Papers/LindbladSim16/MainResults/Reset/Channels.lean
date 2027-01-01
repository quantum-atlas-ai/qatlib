/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Tangent
public import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.FiniteDiamondNorm

@[expose] public section

/-!
# One stage with and without an environment

The approximation problem concerns the same map at each step,
with a freshly prepared environment. These are linear maps on all
matrices, so they may also be used in the full diamond norm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Reset

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults
open Qatlib.Papers.RepeatedLind23.MainResults.Collision

variable {D E : ℕ}

open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
open Qatlib.Foundations.OperatorErrors.OperatorError

/-- Eq. (109), with the initialized coordinate written second. -/
def stage (b : Fin E) (H : Joint D E) (u : ℝ) : Module.End ℂ (Operator D) where
  toFun := riStepFromHamiltonian H (blank b) u
  map_add' X Y := by
    simp only [riStepFromHamiltonian,riStepMap,Matrix.add_kronecker,
      Matrix.mul_add,Matrix.add_mul,Matrix.traceRight_add]
  map_smul' c X := by
    simp only [riStepFromHamiltonian,riStepMap,Matrix.smul_kronecker,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.traceRight_smul,RingHom.id_apply]

/-- The closed-system channel in Eq. (113). -/
def closed (G : Operator D) (u : ℝ) : Module.End ℂ (Operator D) :=
  conjBranch (NormedSpace.exp (exponent G u))

theorem closed_eq {G : Operator D} (h : G.IsHermitian) (u : ℝ) (X : Operator D) :
    closed G u X = pfConjExp (exponent G u) X 1 := by
  rw [closed,conjBranch_apply,← Matrix.exp_conjTranspose,exponent_skew h,pfConjExp,
    one_smul,neg_one_smul]

/-- A reset is contractive in trace norm even on non-Hermitian inputs. -/
theorem stage_le (b : Fin E) {H : Joint D E} (hH : H.IsHermitian) (u : ℝ)
    (X : Operator D) : (stage b H u X).traceNorm ≤ X.traceNorm :=
  step_le hH (blank_density b) u X

/-- Closed evolution is a trace-norm contraction. -/
theorem closed_le {G : Operator D} (h : G.IsHermitian) (u : ℝ) (X : Operator D) :
    (closed G u X).traceNorm ≤ X.traceNorm := by
  rw [closed_eq h]
  exact conjugate_le _ _ (exponent_skew h u) _

/-- The closed-system channel fixes a scalar multiple of the identity. -/
theorem closed_scalar {G : Operator D} (h : G.IsHermitian) (u : ℝ) (c : ℂ) :
    closed G u (c • (1 : Operator D)) = c • (1 : Operator D) := by
  have he : NormedSpace.exp (exponent G u) ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    by simpa only [exponent,neg_mul] using hermitian_exp_mem_unitaryGroup G h u
  rw [map_smul,closed,conjBranch_apply,Matrix.mul_one]
  exact congrArg (c • ·) he.2

/-- Every input has the same trace norm after the closed-system step. -/
theorem closed_norm {G : Operator D} (h : G.IsHermitian) (u : ℝ) (X : Operator D) :
    (closed G u X).traceNorm = X.traceNorm := by
  apply le_antisymm (closed_le h u X)
  let U := NormedSpace.exp (exponent G u)
  have he : U ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    simpa only [U,exponent,neg_mul] using hermitian_exp_mem_unitaryGroup G h u
  have hi : Uᴴ * U = 1 := he.1
  have hn := l2_norm_unitary_le_one he
  have hb := Matrix.traceNorm_sandwich_le (M := closed G u X)
    (show ‖Uᴴ‖ ≤ 1 by rwa [Matrix.l2_opNorm_conjTranspose]) hn
  change (Uᴴ * (U * X * Uᴴ) * U).traceNorm ≤ _ at hb
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,one_mul,Matrix.mul_assoc,hi,mul_one] at hb
  exact hb

end Qatlib.Papers.LindbladSim16.MainResults.Reset
