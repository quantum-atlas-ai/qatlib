/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiBlock.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Costed two-level rotations with both choices of output pivot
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

/-- The numerical Givens rule, paired with the proof of unitarity. -/
def turn (a b : ℂ) : Run (Matrix.unitaryGroup Bool ℂ) :=
  ⟨⟨(Givens.rotation a b).value,(Givens.rotation_correct a b).1⟩,(Givens.rotation a b).work⟩

theorem turn_work (a b : ℂ) : (turn a b).work ≤ 21 := by
  change (Givens.rotation a b).work ≤ _
  rw [Givens.rotation_work]
  split <;> decide

theorem clear_second (a b : ℂ) :
    let R := (turn a b).value.val
    R true false * a + R true true * b = 0 := (Givens.rotation_correct a b).2

theorem zero (a b : ℂ) (h : (Givens.radius a b).value = 0) :
    a = 0 ∧ b = 0 ∧ (turn a b).value.val = 1 := by
  have he : (Givens.radius a b).value^2 = ‖a‖^2 + ‖b‖^2 := by
    rw [Givens.radius_value,Real.sq_sqrt (by positivity)]
  rw [h] at he
  refine ⟨norm_eq_zero.mp ?_,norm_eq_zero.mp ?_,?_⟩
  · nlinarith [sq_nonneg ‖b‖,norm_nonneg a]
  · nlinarith [sq_nonneg ‖a‖,norm_nonneg b]
  change (Givens.rotation a b).value = _
  rw [Givens.rotation,Run.bind,ite_eq_left h]

theorem nonzero (a b : ℂ) (h : (Givens.radius a b).value ≠ 0) :
    (turn a b).value.val = knownGivensBlock a b (Givens.radius a b).value := by
  change (Givens.rotation a b).value = _
  rw [Givens.rotation,Run.bind,ite_eq_right h]
  exact Givens.block_value _ _ _

theorem clear_first (a b : ℂ) :
    let R := (turn (conj b) (-conj a)).value.val
    R false false * a + R false true * b = 0 := by
  dsimp only
  by_cases h : (Givens.radius (conj b) (-conj a)).value = 0
  · obtain ⟨hb,ha,_⟩ := zero _ _ h
    have ha' : a = 0 := by simpa using ha
    have hb' : b = 0 := by simpa using hb
    simp [ha',hb']
  rw [nonzero _ _ h]
  simp only [knownGivensBlock,star_neg,Complex.star_def,starRingEnd_self_apply]
  ring

end Qatlib.Papers.QImagTime19.MainResults.JacobiBlock
