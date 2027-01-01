/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Perpendicular
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Changing preparation coordinates in the amplification proof

The purifier can either be initialized separately or folded into the
controlled unitary. The two descriptions agree on the initialized column.
The residual vectors in the source equations are constructed explicitly.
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

omit [DecidableEq I] in
/-- Putting the state preparation Q into the forward and inverse
unitaries implements exactly the projector for the prepared input. -/
theorem absorb_prepare (U P : Matrix H H ℂ) {Q : Matrix H H ℂ}
    (hq : Q ∈ Matrix.unitaryGroup _ ℂ) (V : Matrix H I ℂ) :
    amplify (U * Q) V P * V = amplify U (Q * V) P * (Q * V) := by
  rw [amplify,amplify,← transport hq V,Matrix.conjTranspose_mul]
  simp only [Matrix.neg_mul,Matrix.mul_assoc]

omit [DecidableEq I] in
/-- The two equations defining the residual vectors always admit
solutions if these vectors need not have unit norm. -/
theorem residual_vectors {U : Matrix H H ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (V Z : Matrix H I ℂ) (x : QState I) :
    ∃ b w : QState H,
      U *ᵥ (V *ᵥ x) = (1/2 : ℂ) • (Z *ᵥ x) + ((Real.sqrt 3 : ℂ)/2) • b ∧
      U *ᵥ w = ((Real.sqrt 3 : ℂ)/2) • (Z *ᵥ x) - (1/2 : ℂ) • b := by
  let a := (Real.sqrt 3 : ℂ)/2
  let b := a⁻¹ • (U *ᵥ (V *ᵥ x) - (1/2 : ℂ) • (Z *ᵥ x))
  have ha : a ≠ 0 := by unfold a; positivity
  refine ⟨b,Uᴴ *ᵥ (a • (Z *ᵥ x) - (1/2 : ℂ) • b),?_,?_⟩
  · change _ = _ + a • b
    rw [show a • b = _ from smul_inv_smul₀ ha _,add_sub_cancel]
  · rw [Matrix.mulVec_mulVec,show U * Uᴴ = 1 from hu.2,Matrix.one_mulVec]

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
