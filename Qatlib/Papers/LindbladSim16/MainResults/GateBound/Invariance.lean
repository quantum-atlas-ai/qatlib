/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Transport

@[expose] public section

/-!
# Unused clean work bits do not affect the channel

The equality holds for the entire matrix channel, including coherent
inputs, and allows arbitrary finite changes of work-wire names.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

/-- The program on an enlarged workspace. -/
def enlarge (u : Program W A g) (e : A ↪ B) : Program W B g := fun i => (u i).move e

variable (e : A ↪ B)

theorem matrix_image (u : Program W A g) :
    (∀ x y, matrix u x y = matrix (enlarge u e) (extend e x) (extend e y)) ∧
    (∀ x ∉ Set.range (extend (W := W) e), ∀ y,
      matrix (enlarge u e) x (extend e y) = 0) := by
  induction g with
  | zero =>
    constructor
    · intro x y
      simp [matrix,Matrix.one_apply,(extend_injective e).eq_iff]
    · intro x hx y
      have hn : x ≠ extend e y := fun h => hx ⟨_,h.symm⟩
      simp [matrix,hn]
  | succ g ih =>
    let v := fun i : Fin g => u i.succ
    obtain ⟨ha,hb⟩ := ih v
    constructor
    · intro x y
      change ((u 0).place * matrix v) x y =
        (((u 0).move e).place * matrix (enlarge v e)) (extend e x) (extend e y)
      rw [Matrix.mul_apply,Matrix.mul_apply]
      refine Fintype.sum_of_injective _ (extend_injective e) _ _ ?_ ?_
      · intro i hi
        rw [hb i hi,mul_zero]
      · intro i
        rw [place_move,ha i y]
    · intro x hx y
      change (((u 0).move e).place * matrix (enlarge v e)) x (extend e y) = _
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ Set.range (extend (W := W) e)
      · obtain ⟨j,rfl⟩ := hi
        rw [place_off _ _ hx,zero_mul]
      · rw [hb i hi,mul_zero]

theorem on_work (u : Program W A g) (y : A → Bool) :
    slice (clean u) y = slice (clean (enlarge u e)) (fill e y) := by
  ext i j
  change clean u (y,i) j = clean (enlarge u e) (fill e y,i) j
  rw [clean_entry,clean_entry,(matrix_image e u).1]
  simp only [extend,fill_blank]

theorem off_work (u : Program W A g) (y : B → Bool) (hy : y ∉ Set.range (fill e)) :
    slice (clean (enlarge u e)) y = 0 := by
  ext i j
  have hx : (y,i) ∉ Set.range (extend (W := W) e) := by
    rintro ⟨x,hx⟩
    exact hy ⟨x.1,congrArg Prod.fst hx⟩
  change clean (enlarge u e) (y,i) j = 0
  rw [clean_entry]
  simpa only [extend,fill_blank] using (matrix_image e u).2 _ hx (blank A,j)

/-- Clean ancillary extension and wire renaming leave the unconditional
channel unchanged. -/
theorem map_enlarge (u : Program W A g) :
    (realize u).map = (realize (enlarge u e)).map := by
  apply LinearMap.ext
  intro X
  change discard (clean u) X = discard (clean (enlarge u e)) X
  simp only [Circuit.discard,MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  refine Fintype.sum_of_injective _ (fill_injective e) _ _ ?_ ?_
  · intro y hy
    rw [off_work e u y hy,Matrix.zero_mul,Matrix.zero_mul]
  · intro y
    rw [on_work e u y]

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
