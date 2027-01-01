/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Rows
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.CoordinateFiber
public import Qatlib.Concepts.Linear.Access.BlockEncoding.StateBlockEncoding.Basic

@[expose] public section

/-!
# Multiplexed prepare–select–unprepare for channel rows

The zero-mass case uses the identity unitary. The prepared amplitude of
that row vanishes, so no normalized vector of zero norm is required.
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

variable {J A : Type} [Fintype A] [DecidableEq A] (R : Rows D J A)

/-- The indicator unitary with the phases of the coefficients absorbed
in its selected gates. -/
def row (z : A) (j : J) : Matrix (A × Fin D) (A × Fin D) ℂ :=
  if 0 < R.mass j then coefficientLCUUnitary (R.coeff j) (R.gate j) z else 1

theorem row_unitary (z : A) (j : J) : R.row z j ∈ Matrix.unitaryGroup _ ℂ := by
  rw [row]
  split
  · exact coefficientLCUUnitary_unitary _ _ _ ‹0 < R.mass j› (R.unitary j)
  · exact one_mem _

omit [Fintype A] in
private theorem fiber (z : A) :
    prepareLift (I := Fin D) (Qatlib.Foundations.PureStateMath.Ket z) = encodingFiber z := by
  ext ⟨a,i⟩ j
  by_cases ha : a = z <;> simp [prepareLift,encodingFiber,Qatlib.Foundations.PureStateMath.Ket,ha]

/-- Scaling a successful row block by its mass recovers its input matrix. -/
theorem row_recover (z : A) (j : J) :
    (R.mass j : ℂ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber z) (R.row z j) (encodingFiber z) =
      R.op j := by
  rw [row]
  split
  next hp =>
    rw [← fiber,coefficientLCUUnitary_compress _ _ _ hp,op,Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hn : (R.mass j : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [smul_smul,show coefficientMass (R.coeff j) = R.mass j from rfl,
      mul_div_cancel₀ _ hn]
  next hn =>
    have hz := le_antisymm (le_of_not_gt hn) (R.mass_nonneg j)
    rw [R.zero_row j hz,hz,Complex.ofReal_zero,zero_smul]

theorem row_entry (z : A) (j : J) (x y : Fin D) :
    (R.mass j : ℂ) * R.row z j (z,x) (z,y) = R.op j x y := by
  have h := congrArg (fun M : Operator D => M x y) (R.row_recover z j)
  simpa only [Matrix.smul_apply,smul_eq_mul,compress_encodingFiber_eq] using h

variable [Fintype J] [DecidableEq J]

/-- Prepare the purifier, apply its selected indicator unitary and
reassociate the resulting ancillary registers. -/
def circuit (j₀ : J) (z : A) :
    Matrix ((J × A) × Fin D) ((J × A) × Fin D) ℂ :=
  let e := (Equiv.prodAssoc J A (Fin D)).symm
  Matrix.reindex e e (select (R.row z) *
    (nonnegativePrepare R.mu j₀ ⊗ₖ (1 : Matrix (A × Fin D) (A × Fin D) ℂ)))

theorem circuit_unitary (j₀ : J) (z : A) (h : 0 < R.weight) :
    R.circuit j₀ z ∈ Matrix.unitaryGroup _ ℂ :=
  unitaryGroup_reindex _ (mul_mem (select_unitary _ (R.row_unitary z))
    (Matrix.kronecker_mem_unitary
      (nonnegativePrepare_unitary _ _ R.mu_nonneg (R.mu_sq h)) (one_mem _)))

end Rows

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
