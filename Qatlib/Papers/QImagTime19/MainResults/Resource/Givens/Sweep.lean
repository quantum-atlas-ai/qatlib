/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Deterministic column elimination

Visit the prescribed rows in order. Each step changes the stored
matrix by a Givens rotation and records that same two-level instruction.
An already zero pair records an identity block to keep the schedule
independent of the entries of the matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One column sweep returns both the transformed matrix and its
elimination instructions in execution order. -/
def sweep (x : I) : List I → Matrix I I ℂ →
    Run (Matrix I I ℂ × List (TwoLevelInstruction I))
  | [], U => ⟨(U, []), 0⟩
  | y :: ys, U =>
    let B := rotation (U x x) (U y x)
    let W := rows x y B.value U
    let r := sweep x ys W.value
    ⟨(r.value.1, .pair x y B.value :: r.value.2), B.work + W.work + r.work⟩

theorem sweep_length (x : I) (ys : List I) (U : Matrix I I ℂ) :
    (sweep x ys U).value.2.length = ys.length := by
  induction ys generalizing U with
  | nil => rfl
  | cons y ys ih =>
    rw [sweep, List.length_cons, List.length_cons]
    exact congrArg Nat.succ (ih _)

/-- A column with L entries to clear costs at most L constructions
of a block and L updates of two complete rows. -/
theorem sweep_work (x : I) (ys : List I) (U : Matrix I I ℂ) :
    (sweep x ys U).work ≤ (21 + 28 * Fintype.card I) * ys.length := by
  induction ys generalizing U with
  | nil => simp [sweep]
  | cons y ys ih =>
    dsimp only [sweep]
    rw [List.length_cons, mul_add, mul_one, add_comm _ (21 + _), rows_work]
    refine add_le_add (add_le_add_left ?_ _) (ih _)
    rw [rotation_work]
    split <;> decide

/-- A sweep preserves all rows outside its support and clears every
specified entry. The instruction list is legal and its program
computes the same transformation as the arithmetic update. -/
theorem sweep_spec {x : I} {ys : List I} (hx : x ∉ ys) (U : Matrix I I ℂ) :
    let r := (sweep x ys U).value
    (∀ g ∈ r.2, twoLevelLegal g) ∧ r.1 = twoLevelProgram r.2 * U ∧
      (∀ z ∈ ys, r.1 z x = 0) ∧ (∀ z, z ≠ x → z ∉ ys → r.1 z = U z) := by
  induction ys generalizing U with
  | nil =>
    simp [sweep, twoLevelProgram]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (List.mem_cons.mpr (Or.inl h))
    have hxt : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    let B := (rotation (U x x) (U y x)).value
    let W := (rows x y B U).value
    let r := (sweep x ys W).value
    obtain ⟨hleg, hmat, hzero, hout⟩ := ih hxt W
    change (∀ g ∈ TwoLevelInstruction.pair x y B :: r.2, twoLevelLegal g) ∧
      r.1 = twoLevelProgram (.pair x y B :: r.2) * U ∧
      (∀ z ∈ y :: ys, r.1 z x = 0) ∧ (∀ z, z ≠ x → z ∉ y :: ys → r.1 z = U z)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨hxy, (rotation_correct _ _).1⟩
      · exact hleg _ hg
    · rw [twoLevelProgram_cons, Matrix.mul_assoc, ← rows_value hxy]
      exact hmat
    · intro z hz
      by_cases hm : z ∈ ys
      · exact hzero z hm
      have he : z = y := (List.mem_cons.mp hz).resolve_right hm
      subst z
      rw [hout y hxy.symm hm]
      exact rows_zero hxy U
    · intro z hz hm
      have hy : z ≠ y := fun h => hm (List.mem_cons.mpr (Or.inl h))
      exact (hout z hz (fun h => hm (List.mem_cons_of_mem y h))).trans
        (rows_outside hz hy B U)

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
