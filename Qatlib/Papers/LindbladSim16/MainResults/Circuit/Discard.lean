/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Fresh

@[expose] public section

/-!
# Discarding the ancillas of a column matrix

This linear map takes the partial trace after the system is embedded by
the supplied columns. It is completely positive, and trace-preserving
when those columns are isometric.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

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

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

/-- Extract a single ancillary block of the output columns. -/
def slice (V : Matrix (A × Fin D) (Fin D) ℂ) (a : A) : Operator D :=
  fun i j => V (a,i) j

theorem slice_columns (K : A → Operator D) : slice (columns K) = K := rfl

theorem columns_slice (V : Matrix (A × Fin D) (Fin D) ℂ) : columns (slice V) = V := rfl

variable [Fintype A] (V : Matrix (A × Fin D) (Fin D) ℂ)

/-- Trace out the full ancillary register after the column map V. -/
def discard : Module.End ℂ (Operator D) := MatrixMap.of_kraus (slice V) (slice V)

theorem discard_apply (X : Operator D) :
    discard V X = (V * X * Vᴴ).traceLeft := by
  rw [discard,← columns_slice V,columns_reduce,slice_columns]
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]

theorem discard_cp : MatrixMap.IsCompletelyPositive (discard V) := MatrixMap.of_kraus_CP _

theorem discard_tp (h : IsIsometry V) : MatrixMap.IsTracePreserving (discard V) := by
  apply MatrixMap.IsTracePreserving.of_kraus_isTracePreserving
  rw [← columns_gram]
  exact h

/-- The unconditional channel of any isometric column matrix. -/
def reduced (h : IsIsometry V) : QuantumChannel D D :=
  ⟨discard V,(Qatlib.Concepts.ChannelTheory.Stinespring.completelyPositive_iff_physlib _).mpr
    (discard_cp V),discard_tp V h⟩

/-- Lift the data index of every ancillary branch by a free reference. -/
def lifted (r : ℕ) := columns (fun a => slice V a ⊗ₖ (1 : Operator r))

theorem discard_reference {r : ℕ} (X : Joint D r) :
    tensorLeft (discard V) X = (lifted V r * X * (lifted V r)ᴴ).traceLeft := by
  rw [discard,kraus_reference,lifted,columns_reduce]


theorem lifted_norm (r : ℕ) : ‖lifted V r‖ ≤ ‖V‖ := by
  have he : ‖lifted V r‖^2 ≤ ‖V‖^2 := by
    rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,lifted,columns_gram,gram_reference,
      ← columns_gram,columns_slice,l2_norm_kronecker,sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
    exact mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le
  exact le_of_sq_le_sq he (norm_nonneg _)

omit [Fintype A] in
theorem lifted_sub (W : Matrix (A × Fin D) (Fin D) ℂ) (r : ℕ) :
    lifted (V-W) r = lifted V r - lifted W r := by
  ext ⟨a,i,j⟩ ⟨k,l⟩
  simp only [lifted,columns,slice,Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
