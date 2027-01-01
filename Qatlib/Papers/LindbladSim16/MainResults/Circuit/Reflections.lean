/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Fresh
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Amplification with different input and output projectors

The input range may be a proper subspace of the accepted output space.
Conjugating the first reflection reduces the proof to the columns of the
original circuit.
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

/-- Two-reflection circuit of Eq. (84). V embeds the initialized state,
while P accepts the desired output indicators. -/
def amplify (U : Matrix H H ℂ) (V : Matrix H I ℂ) (P : Matrix H H ℂ) :=
  -(U * ReflectionAbout (rangeProjector V) * Uᴴ * ReflectionAbout P * U)

theorem amplify_unitary {U P : Matrix H H ℂ} {V : Matrix H I ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : IsIsometry V)
    (hp : IsOrthogonalProjector P) : amplify U V P ∈ Matrix.unitaryGroup _ ℂ := by
  have hr := reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hv)
  have h := mul_mem (mul_mem (mul_mem (mul_mem hu hr) (adjoint_unitary hu))
    (reflectionAbout_unitary hp)) hu
  rwa [amplify,Matrix.mem_unitaryGroup_iff,star_neg,neg_mul_neg,← Matrix.mem_unitaryGroup_iff]

omit [DecidableEq I] in
theorem transport {U : Matrix H H ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (V : Matrix H I ℂ) :
    U * ReflectionAbout (rangeProjector V) * Uᴴ = ReflectionAbout (rangeProjector (U * V)) := by
  have he : U * Uᴴ = 1 := hu.2
  simp only [ReflectionAbout,rangeProjector,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.conjTranspose_mul,he,Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq H] [Fintype I] in
/-- The exact compressed success observable, Eq. (86). -/
theorem observable {Y Z : Matrix H I ℂ} {P : Matrix H H ℂ}
    (hp : IsOrthogonalProjector P) (h : P * Y = (1/2 : ℂ) • Z) :
    Yᴴ * (P * Y) = (1/4 : ℂ) • (Zᴴ * Z) := by
  have h₁ : P * P = P := hp.1
  have h₂ : Pᴴ = P := hp.2
  have he : Yᴴ * (P * Y) = (P * Y)ᴴ * (P * Y) := by
    rw [Matrix.conjTranspose_mul,h₂,Matrix.mul_assoc,← Matrix.mul_assoc P P,h₁]
  rw [he,h,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,star_div₀,star_one,
    star_ofNat]
  module

theorem reflected {Y Z : Matrix H I ℂ} {P : Matrix H H ℂ}
    (hy : IsIsometry Y) (hp : IsOrthogonalProjector P)
    (h : P * Y = (1/2 : ℂ) • Z) :
    -(ReflectionAbout (rangeProjector Y) * ReflectionAbout P * Y) =
      Z + Y * (1 - Zᴴ * Z) := by
  have he := observable hp h
  rw [h,Matrix.mul_smul] at he
  have hy' : Yᴴ * Y = 1 := hy
  simp only [ReflectionAbout,rangeProjector,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,hy',he,h]
  module

/-- Eq. (98) with the exact error matrix, for every input. -/
theorem amplify_columns {U P : Matrix H H ℂ} {V Z : Matrix H I ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hv : IsIsometry V)
    (hp : IsOrthogonalProjector P) (h : P * (U * V) = (1/2 : ℂ) • Z) :
    amplify U V P * V = Z + U * V * (1 - Zᴴ * Z) := by
  have hy : IsIsometry (U * V) := by
    have hu' : Uᴴ * U = 1 := hu.1
    unfold IsIsometry
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu',Matrix.one_mul]
    exact hv
  rw [amplify,transport hu,Matrix.neg_mul,Matrix.mul_assoc _ U V]
  exact reflected hy hp h

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
