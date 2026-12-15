/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.BlockEncoding.Basic
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.TensorRegistersDefs
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockBits

@[expose] public section

/-!
# Local norm calculations for physical site operators

These coordinate embeddings allow a gate block to map between
different phase subspaces. Tensoring with the spectator register
preserves contractivity on the full physical Hilbert space.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
open Qatlib.Concepts.BlockEncoding.Encoding (matrix_one_norm_le)
open Qatlib.Concepts.ReferenceError.RefTraceError (l2_norm_kronecker_le)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate l2_norm_relabelGate)

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- An injection of coordinate labels is represented by single-entry columns. -/
def coordinateFrame {I A : Type*} [DecidableEq I] (e : A ↪ I) : Matrix I A ℂ :=
  fun i a => if i = e a then 1 else 0

/-- Coordinate columns are orthonormal when the embedding is injective. -/
theorem coordinate_frame_isometry {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] (e : A ↪ I) : (coordinateFrame e)ᴴ * coordinateFrame e = 1 := by
  classical
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (e a)]
  · simp [Matrix.conjTranspose_apply, coordinateFrame, Matrix.one_apply, e.injective.eq_iff]
  · intro i _ hi
    simp [Matrix.conjTranspose_apply, coordinateFrame, hi]
  · simp

/-- Insert the local coefficient matrix between its input and output phase frames. -/
def coordinateBlock {I A : Type*} [Fintype A] [DecidableEq I]
    (f g : A ↪ I) (U : Matrix A A ℂ) : Matrix I I ℂ :=
  coordinateFrame f * U * (coordinateFrame g)ᴴ

/-- A block between two phase frames has no larger norm than its coefficient matrix. -/
theorem coordinate_block_norm {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] (f g : A ↪ I) (U : Matrix A A ℂ) :
    ‖coordinateBlock f g U‖ ≤ ‖U‖ := by
  have hf : ‖coordinateFrame f‖ ≤ 1 :=
    Qatlib.Concepts.BlockEncoding.Encoding.IsIsometry.norm_le_one (coordinate_frame_isometry f)
  have hg : ‖(coordinateFrame g)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact Qatlib.Concepts.BlockEncoding.Encoding.IsIsometry.norm_le_one (coordinate_frame_isometry g)
  calc
    _ ≤ ‖coordinateFrame f * U‖ * ‖(coordinateFrame g)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖coordinateFrame f * U‖ := mul_le_of_le_one_right (norm_nonneg _) hg
    _ ≤ ‖coordinateFrame f‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖U‖ := mul_le_of_le_one_left (norm_nonneg _) hf

/-- The embedded block uses the decoded coefficient precisely when both phase words are in range. -/
theorem coordinate_block_entry {I A : Type*} [Fintype A] [DecidableEq I]
    (f g : A ↪ I) (df dg : I → A) (hf : ∀ a, df (f a) = a) (hg : ∀ a, dg (g a) = a)
    (U : Matrix A A ℂ) (i j : I) :
    coordinateBlock f g U i j =
      if f (df i) = i ∧ g (dg j) = j then U (df i) (dg j) else 0 := by
  classical
  unfold coordinateBlock
  rw [Matrix.mul_apply, Finset.sum_eq_single (dg j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (df i)]
    · simp only [coordinateFrame, Matrix.conjTranspose_apply]
      by_cases hi : i = f (df i)
      · by_cases hj : j = g (dg j)
        · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi.symm, hj.symm⟩]
          simp
        · rw [ite_eq_left hi, ite_eq_right hj, ite_eq_right (fun h => hj h.2.symm)]
          simp
      · have hn : ¬ (f (df i) = i ∧ g (dg j) = j) := fun h => hi h.1.symm
        rw [ite_eq_right hi, ite_eq_right hn]
        simp
    · intro a _ ha
      have hn : i ≠ f a := fun he => ha ((congrArg df he).trans (hf a)).symm
      simp [coordinateFrame, hn]
    · simp
  · intro a _ ha
    have hn : j ≠ g a := fun he => ha ((congrArg dg he).trans (hg a)).symm
    simp [Matrix.conjTranspose_apply, coordinateFrame, hn]
  · simp

/-- Lifting a local matrix against any spectator register does not increase its norm. -/
theorem local_lift_norm_le {I A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : I ≃ A × B) (U : Matrix A A ℂ) : ‖partitionLift e U‖ ≤ ‖U‖ := by
  change ‖relabelGate e.symm (U ⊗ₖ (1 : Matrix B B ℂ))‖ ≤ ‖U‖
  rw [l2_norm_relabelGate]
  exact (l2_norm_kronecker_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) matrix_one_norm_le)

/-- A physical local lift acts as identity on the spectator label. -/
theorem local_lift_entry {I A B : Type*} [DecidableEq B]
    (e : I ≃ A × B) (U : Matrix A A ℂ) (i j : I) :
    partitionLift e U i j = if (e i).2 = (e j).2 then U (e i).1 (e j).1 else 0 := by
  unfold partitionLift
  rw [Matrix.reindex_apply, Equiv.symm_symm]
  change U (e i).1 (e j).1 * (1 : Matrix B B ℂ) (e i).2 (e j).2 = _
  by_cases h : (e i).2 = (e j).2 <;> simp [Matrix.one_apply, h]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
