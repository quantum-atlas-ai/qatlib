/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalBound.Idle

@[expose] public section

/-!
# The channel cannot damp a coherence on an idle wire

A bit flip on the wire commutes with every Kraus block. Acting on the
vacuum produces the off-diagonal matrix unit used for the test.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

/-- The unitary bit flip on a single system wire. -/
def flip (i : W) := Qatlib.Foundations.PureStateMath.permMatrix (flipIndex i)

theorem flip_unitary (i : W) : flip i ∈ Matrix.unitaryGroup _ ℂ :=
  permMatrix_unitary (flip_self _)

theorem flip_sq (i : W) : flip i * flip i = 1 := permMatrix_mul_self (flip_self _)

theorem flip_left (i : W) (M : Operator (dim W)) (x y : Fin (dim W)) :
    (flip i * M) x y = M (flipIndex i x) y := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (flipIndex i x)]
  · simp [flip,Qatlib.Foundations.PureStateMath.permMatrix,flip_self i x]
  · intro j _ hj
    have hx : x ≠ flipIndex i j := by
      intro he
      exact hj (by rw [he,flip_self i j])
    simp [flip,Qatlib.Foundations.PureStateMath.permMatrix,hx]
  · simp

theorem flip_right (i : W) (M : Operator (dim W)) (x y : Fin (dim W)) :
    (M * flip i) x y = M x (flipIndex i y) := by
  simp [flip,Qatlib.Foundations.PureStateMath.permMatrix,Matrix.mul_apply]

theorem flip_empty (i : W) : flipIndex i (basis W ∅) = basis W {i} := by
  simp [flipIndex,toggle]

theorem flip_probe (i : W) :
    flip i * probe (∅ : Finset W) = probe {i} := by
  ext x y
  rw [flip_left]
  have he : basis W ∅ = flipIndex i x ↔ basis W {i} = x := by
    rw [← (flip_self i).injective.eq_iff,flip_empty,flip_self i x]
  simp only [probe,Matrix.single_apply,he]

theorem flip_commutes (u : Program W A g) {i : W} (hi : Idle u i) (a : A → Bool) :
    slice (clean u) a * flip i = flip i * slice (clean u) a := by
  ext x y
  rw [flip_left,flip_right]
  simpa only [flip_self i x] using block_flip u hi a (flipIndex i x) y

theorem idle_action (u : Program W A g) {i : W} (hi : Idle u i) (X : Operator (dim W)) :
    (realize u).map (flip i * X) = flip i * (realize u).map X := by
  change Circuit.discard (clean u) _ = _ * Circuit.discard (clean u) _
  simp only [Circuit.discard,MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,
    AddHom.coe_mk,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc,flip_commutes u hi]
  simp only [Matrix.mul_assoc]

end Qatlib.Papers.LindbladSim16.MainResults.LocalBound
