/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Select

@[expose] public section

/-!
# Successful indicator block without trace preservation

The resulting Kraus amplitudes are exact for a general CP map. No claim
is made that the other component has a fixed norm on unit inputs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Decomposition

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

namespace Rows

variable {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A)

theorem circuit_entry (j₀ : J) (z : A) (j : J) (a : A) (x y : Fin D) :
    R.circuit j₀ z ((j,a),x) ((j₀,z),y) =
      (R.mu j : ℂ) * R.row z j (a,x) (z,y) := by
  change (select (R.row z) * (nonnegativePrepare R.mu j₀ ⊗ₖ
    (1 : Matrix (A × Fin D) (A × Fin D) ℂ))) (j,(a,x)) (j₀,(z,y)) = _
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · dsimp only [select,Matrix.of_apply,Matrix.kronecker_apply]
    rw [Finset.sum_eq_single (z,y)]
    · simp [nonnegativePrepare_column R.mu j₀ R.mu_nonneg,mul_comm]
    · intro i _ hi
      simp [hi]
    · simp
  · intro k _ hk
    simp [select,Ne.symm hk]
  · simp

/-- Eq. (29) as a projection formula. It includes all zero-mass rows
and does not assume trace preservation. -/
theorem success (j₀ : J) (z : A) (j : J) (x y : Fin D) :
    R.circuit j₀ z ((j,z),x) ((j₀,z),y) =
      (R.root : ℂ)⁻¹ * R.op j x y := by
  rw [R.circuit_entry,mu,Complex.ofReal_div,← R.row_entry z j x y]
  ring

omit [DecidableEq J] [DecidableEq A] in
/-- For a positive total weight, the coefficient on each successful
purifier branch has squared modulus equal to the reciprocal weight. -/
theorem factor_sq :
    ‖(R.root : ℂ)⁻¹‖^2 = 1/R.weight := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,R.root_sq,one_div]

end Rows

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
