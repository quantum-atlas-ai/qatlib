/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Reflections
import Mathlib.Tactic.Module

@[expose] public section

/-!
# The projected perpendicular vector

The Gram defect determines the projection in Lemma 3 exactly. The
vectors solving Eqs. (83) and (85) need no normalization assumption.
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

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.BornBridge

omit [DecidableEq H] [DecidableEq I] [Fintype I] in
theorem doubled {Y Z : Matrix H I ℂ} {P : Matrix H H ℂ}
    (hp : IsOrthogonalProjector P) (h : P * Y = (1/2 : ℂ) • Z) :
    (2 : ℂ) • (Yᴴ * Z) = Zᴴ * Z := by
  have e := observable hp h
  rw [h,Matrix.mul_smul] at e
  calc
    _ = (4:ℂ) • ((1/2 : ℂ) • (Yᴴ * Z)) := by module
    _ = _ := by rw [e]; module

omit [Fintype H] [DecidableEq H] in
private theorem combine {v w z b : QState H}
    (hv : v = (1/2 : ℂ) • z + ((Real.sqrt 3 : ℂ)/2) • b)
    (hw : w = ((Real.sqrt 3 : ℂ)/2) • z - (1/2 : ℂ) • b) :
    v + (Real.sqrt 3 : ℂ) • w = (2:ℂ) • z := by
  have he : (Real.sqrt 3 : ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hv,hw,smul_sub,smul_smul,← mul_div_assoc,← sq,he]
  module

/-- Exact version of the estimate behind Eq. (94), for all vectors
that satisfy the displayed equations in the paper. -/
theorem perpendicular {U P : Matrix H H ℂ} {V Z : Matrix H I ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : IsIsometry V) (hp : IsOrthogonalProjector P)
    (h : P * (U * V) = (1/2 : ℂ) • Z) (x : QState I) (b w : QState H)
    (h₁ : U *ᵥ (V *ᵥ x) =
      (1/2 : ℂ) • (Z *ᵥ x) + ((Real.sqrt 3 : ℂ)/2) • b)
    (h₂ : U *ᵥ w =
      ((Real.sqrt 3 : ℂ)/2) • (Z *ᵥ x) - (1/2 : ℂ) • b) :
    (Real.sqrt 3 : ℂ) • ((rangeProjector V) *ᵥ w) =
      V *ᵥ ((Zᴴ * Z - 1) *ᵥ x) := by
  have hd : (U * V)ᴴ * U = Vᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,show Uᴴ * U = 1 from hu.1,Matrix.mul_one]
  have he : x + (Real.sqrt 3 : ℂ) • (Vᴴ *ᵥ w) = (Zᴴ * Z) *ᵥ x := by
    have hh := congrArg (fun a => (U*V)ᴴ *ᵥ a) (combine h₁ h₂)
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hd,
      show (U*V)ᴴ * (U*V) = 1 by rw [← Matrix.mul_assoc,hd]; exact hv,Matrix.one_mulVec] at hh
    rw [← doubled hp h,Matrix.smul_mulVec]
    exact hh
  rw [rangeProjector,← Matrix.mulVec_mulVec,← Matrix.mulVec_smul,
    Matrix.sub_mulVec,Matrix.one_mulVec,← he,add_sub_cancel_left]

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
