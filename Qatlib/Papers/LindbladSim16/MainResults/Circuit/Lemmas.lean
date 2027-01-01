/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Output
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Projection
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Coordinates

@[expose] public section

/-!
# Lemmas 2 and 3 for the constructed circuit

The bounds arise from its actual repeated row matrix, without a separate
approximate-isometry assumption. State preparation is included in the
forward unitary, as justified by the change of coordinates.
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

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (j₀ : J) (z : A)

/-- Lemma 2 on the exact prescribed circuit, with the input error
measured by the unpadded Kraus defect. -/
theorem lemma2 {n : ℕ} (hp : 0 < R.weight) (h : R.weight ^ n ≤ 4) (x : QState (Fin D)) :
    let U := batch R j₀ z n
    let V := encodingFiber (I := Fin D) (initial j₀ z n)
    let Z := columns (ideal R z n)
    ‖toEuclidean_fromVec (full U (initial j₀ z n) (success z n) *ᵥ (V *ᵥ x) - Z *ᵥ x)‖ ≤
      ‖errorGram R.op n‖ * ‖toEuclidean_fromVec x‖ := by
  have hu := batch_unitary R j₀ z hp h
  have hs := indicator_scaled (success z n) (batch R j₀ z n)
    (initial j₀ z n) (batch_branch R j₀ z n hp)
  have ha := vector_error hu (encodingFiber_isIsometry _) (indicator_projector _ _) hs x
  rw [ideal_defect] at ha
  exact ha

/-- Lemma 3 for every solution of the residual equations. The
initialization projector depends on the blank input frame. -/
theorem lemma3 {n : ℕ} (hp : 0 < R.weight) (h : R.weight ^ n ≤ 4) (x : QState (Fin D)) :
    let U := batch R j₀ z n
    let V := encodingFiber (I := Fin D) (initial j₀ z n)
    let Z := columns (ideal R z n)
    ∀ b w : QState (Tape J A n × Fin D),
      U *ᵥ (V *ᵥ x) = (1/2 : ℂ) • (Z *ᵥ x) + ((Real.sqrt 3 : ℂ)/2) • b →
      U *ᵥ w = ((Real.sqrt 3 : ℂ)/2) • (Z *ᵥ x) - (1/2 : ℂ) • b →
      Real.sqrt 3 * ‖toEuclidean_fromVec ((rangeProjector V) *ᵥ w)‖ ≤
        ‖errorGram R.op n‖ * ‖toEuclidean_fromVec x‖ := by
  intro U V Z b w h₁ h₂
  have hu := batch_unitary R j₀ z hp h
  have hs := indicator_scaled (success z n) (batch R j₀ z n)
    (initial j₀ z n) (batch_branch R j₀ z n hp)
  have ha := perpendicular_bound hu (encodingFiber_isIsometry _)
    (indicator_projector _ _) hs x b w h₁ h₂
  rw [ideal_defect] at ha
  exact ha

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
