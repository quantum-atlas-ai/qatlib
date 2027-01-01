/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Labels

@[expose] public section

/-!
# The residual Gram matrix for a general CP input

The successful matrix and the residual have orthogonal ranges. This
computes the exact norm correction without assuming that the input map
is trace-preserving.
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

variable {I K : Type} [Fintype K] [Fintype I] [DecidableEq K] [DecidableEq I]

theorem fiber_action (U : Matrix (K × I) (K × I) ℂ) (z : K) (a : K × I) (i : I) :
    (U * encodingFiber (I := I) z) a i = U a (z,i) := by
  simp only [Matrix.mul_apply,encodingFiber_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem fiber_iso {U : Matrix (K × I) (K × I) ℂ} (h : U ∈ Matrix.unitaryGroup _ ℂ)
    (z : K) : IsIsometry (U * encodingFiber (I := I) z) := by
  have hu : Uᴴ * U = 1 := h.1
  unfold IsIsometry
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
  exact encodingFiber_isIsometry z

namespace Rows

variable {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A)

/-- Columns accessed by a prepared purifier and fiducial indicator. -/
def prepared (j₀ : J) (z : A) := R.circuit j₀ z * encodingFiber (I := Fin D) (j₀,z)

/-- The scaled-up successful target, before any normalization. -/
def target (z : A) := columns (R.padded z)

/-- Remainder supported outside the success labels. -/
def residual (j₀ : J) (z : A) :=
  R.prepared j₀ z - (R.root : ℂ)⁻¹ • R.target z

theorem residual_zero (j₀ : J) (z : A) (j : J) (x y : Fin D) :
    R.residual j₀ z ((j,z),x) y = 0 := by
  rw [residual,prepared,Matrix.sub_apply,fiber_action,success,Matrix.smul_apply]
  simp [target,columns,padded]

theorem residual_orthogonal (j₀ : J) (z : A) :
    (R.target z)ᴴ * R.residual j₀ z = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨⟨j,a⟩,u⟩ _
  by_cases ha : a = z
  · subst a
    rw [R.residual_zero,mul_zero]
  · simp [target,columns,padded,ha]

omit [DecidableEq J] in
theorem target_gram (z : A) :
    (R.target z)ᴴ * R.target z = ∑ j, (R.op j)ᴴ * R.op j := by
  rw [target,columns_gram,padded_gram]

theorem residual_gram (j₀ : J) (z : A) (h : 0 < R.weight) :
    (R.residual j₀ z)ᴴ * R.residual j₀ z =
      1 - (1/(R.weight : ℂ)) • ∑ j, (R.op j)ᴴ * R.op j := by
  have ha : IsIsometry (R.prepared j₀ z) := fiber_iso (R.circuit_unitary j₀ z h) _
  have hb := R.residual_orthogonal j₀ z
  have hc := congrArg Matrix.conjTranspose hb
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at hc
  have he : R.prepared j₀ z = (R.root : ℂ)⁻¹ • R.target z + R.residual j₀ z := by
    rw [residual,add_sub_cancel]
  unfold IsIsometry at ha
  rw [he] at ha
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_inv₀,Complex.star_def,
    Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,hb,hc,
    smul_zero,add_zero,zero_add,smul_smul,← sq,inv_pow,← Complex.ofReal_pow,R.root_sq,
    target_gram] at ha
  rw [one_div,← ha,add_sub_cancel_left]

end Rows

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
