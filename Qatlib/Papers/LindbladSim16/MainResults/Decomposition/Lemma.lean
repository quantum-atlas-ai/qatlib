/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Residual

@[expose] public section

/-!
# The CP row lemma with its normalization conditions

The interior decomposition has an orthogonal remainder for every CP
list. Its normalized form follows from the Kraus completeness relation.
At the unit endpoint a complete input family has no residual.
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

/-- Correct form of Lemma 1 for 0 < p < 1, as a single matrix identity
on all input vectors. Completeness supplies a normalized remainder. -/
theorem lemma1 (j₀ : J) (z : A) (h : 1 < R.weight) :
    ∃ B : Matrix ((J × A) × Fin D) (Fin D) ℂ,
      R.prepared j₀ z = (R.root : ℂ)⁻¹ • R.target z +
        (Real.sqrt (1-1/R.weight) : ℂ) • B ∧
      (∀ j x y, B ((j,z),x) y = 0) ∧
      (∑ j, (R.op j)ᴴ * R.op j = 1 → IsIsometry B) := by
  have hw : 0 < R.weight := zero_lt_one.trans h
  have hp : 0 < 1-1/R.weight := sub_pos.mpr ((div_lt_one hw).mpr h)
  let a := Real.sqrt (1-1/R.weight)
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  refine ⟨(a : ℂ)⁻¹ • R.residual j₀ z,?_,?_,?_⟩
  · change _ = _ + (a : ℂ) • _
    rw [smul_smul,mul_inv_cancel₀ ha,one_smul,residual,add_sub_cancel]
  · intro j x y
    rw [Matrix.smul_apply,residual_zero,smul_zero]
  · intro hc
    have he : (a : ℂ)^2 = 1-1/(R.weight : ℂ) := by
      rw [← Complex.ofReal_pow]
      unfold a
      rw [Real.sq_sqrt hp.le]
      push_cast
      rfl
    unfold IsIsometry
    rw [Matrix.conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,residual_gram _ _ _ hw,hc,smul_smul,← sq,inv_pow]
    rw [show (1 : Operator D) - (1/(R.weight : ℂ)) • (1 : Operator D) =
      (a : ℂ)^2 • (1 : Operator D) by rw [he,sub_smul,one_smul]]
    rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ ha),one_smul]

/-- With p=1 and a complete Kraus family the projection is exact. -/
theorem complete_endpoint (j₀ : J) (z : A) (h : R.weight = 1)
    (hc : ∑ j, (R.op j)ᴴ * R.op j = 1) :
    R.prepared j₀ z = R.target z := by
  have hp : 0 < R.weight := by rw [h]; exact zero_lt_one
  have he := R.residual_gram j₀ z hp
  rw [hc,h,Complex.ofReal_one,div_one,one_smul,sub_self] at he
  have hz := Matrix.conjTranspose_mul_self_eq_zero.mp he
  rw [residual,root,h,Real.sqrt_one,Complex.ofReal_one,inv_one,one_smul] at hz
  exact sub_eq_zero.mp hz

end Rows

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
