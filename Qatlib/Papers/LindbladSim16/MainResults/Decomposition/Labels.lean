/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Projection

@[expose] public section

/-!
# Successful labels with the indicator retained

Padding the Kraus family by zero on the unsuccessful indicator labels
does not change the completely positive map or its Gram matrix.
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

variable {J A : Type} [Fintype J] [Fintype A] [DecidableEq A] (R : Rows D J A)

/-- Keep the original success indicator in the ancillary label. -/
def padded (z : A) (a : J × A) : Operator D :=
  if a.2 = z then R.op a.1 else 0

theorem padded_map (z : A) :
    MatrixMap.of_kraus (R.padded z) (R.padded z) = MatrixMap.of_kraus R.op R.op := by
  apply LinearMap.ext
  intro X
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single z]
  · simp [padded]
  · intro a _ ha
    simp [padded,ha]
  · simp

theorem padded_gram (z : A) :
    (∑ j, (R.padded z j)ᴴ * R.padded z j) = ∑ j, (R.op j)ᴴ * R.op j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single z]
  · simp [padded]
  · intro a _ ha
    simp [padded,ha]
  · simp

/-- Pointwise form of the successful projection, with a fixed indicator. -/
theorem projected [DecidableEq J] (j₀ : J) (z : A) (a : J × A) (x y : Fin D) :
    (if a.2 = z then R.circuit j₀ z (a,x) ((j₀,z),y) else 0) =
      (R.root : ℂ)⁻¹ * R.padded z a x y := by
  rcases a with ⟨j,b⟩
  by_cases hb : b = z
  · subst b
    simpa only [padded,ite_true] using R.success j₀ z j x y
  · simp [padded,hb]

end Rows

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
