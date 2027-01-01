/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiBlock.Turn
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Map two orthogonal columns onto separate coordinate axes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiBlock

open Matrix
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth (knownGivensBlock)

/-- A zero first column still leaves an arbitrary second column. In that
case rotate the latter onto the second axis. The charge allows six real
tests and four sign changes in addition to the rotation. -/
def align (Y : Matrix Bool Bool ℂ) :=
  let R := if Y false false = 0 ∧ Y true false = 0 then
    turn (conj (Y true true)) (-conj (Y false true))
    else turn (Y false false) (Y true false)
  (⟨(),10⟩ : Run Unit).bind fun _ => R

theorem align_work (Y : Matrix Bool Bool ℂ) : (align Y).work ≤ 31 := by
  unfold align
  split <;> exact Nat.add_le_add (le_refl 10) (turn_work _ _)

private theorem regular (Y : Matrix Bool Bool ℂ) (U : Matrix.unitaryGroup Bool ℂ)
    (h : (Yᴴ * Y) true false = 0) (hn : ¬ (Y false false = 0 ∧ Y true false = 0))
    (hz : (U.val * Y) true false = 0) :
    (U.val * Y) false true = 0 := by
  let Z := U.val*Y
  have hu : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.property
  have he : U.valᴴ * Z = Y := by unfold Z; rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hp : Z false false ≠ 0 := by
    intro h0
    apply hn
    change Z true false = 0 at hz
    rw [←he]
    simp [Matrix.mul_apply,h0,hz]
  have hZ : (Zᴴ * Z) true false = 0 := by
    calc
      _ = (Yᴴ * (U.valᴴ * Z)) true false := by
        have hzz : Zᴴ = Yᴴ * U.valᴴ := by unfold Z; rw [Matrix.conjTranspose_mul]
        rw [hzz,Matrix.mul_assoc]
      _ = 0 := by rw [he,h]
  change Z true false = 0 at hz
  simp [Matrix.mul_apply,hz,hp] at hZ
  exact hZ

theorem align_correct (Y : Matrix Bool Bool ℂ) (h : (Yᴴ * Y) true false = 0) :
    let L := (align Y).value.val
    (L * Y) true false = 0 ∧ (L * Y) false true = 0 := by
  dsimp only [align,Run.bind]
  split
  next h0 =>
    refine ⟨?_,?_⟩
    · simp [Matrix.mul_apply,h0.1,h0.2]
    · simpa [Matrix.mul_apply,add_comm] using clear_first (Y false true) (Y true true)
  next hn =>
    have hz : ((turn (Y false false) (Y true false)).value.val * Y) true false = 0 := by
      simpa [Matrix.mul_apply,add_comm] using clear_second (Y false false) (Y true false)
    exact ⟨hz,regular Y _ h hn hz⟩

end Qatlib.Papers.QImagTime19.MainResults.JacobiBlock
