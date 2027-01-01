/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy.Search
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accumulate the exact left and right rotations in a two-sided solve
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiIteration

open Matrix
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry scan pairs embed block)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {D : ℕ}

/-- Maintain the transformed matrix together with its two basis changes. -/
structure Frame (I : Type) [Fintype I] [DecidableEq I] where
  /-- Current matrix with a generally nonzero off-diagonal part. -/
  current : Matrix I I ℂ
  /-- Product of all left rotations in execution order. -/
  left : Matrix.unitaryGroup I ℂ
  /-- Product of right rotations before taking the adjoint. -/
  right : Matrix.unitaryGroup I ℂ

def Represents (X : Matrix I I ℂ) (F : Frame I) : Prop :=
  F.current = F.left.val * X * F.right.valᴴ

def initial (X : Matrix I I ℂ) : Frame I := ⟨X,1,1⟩

theorem start (X : Matrix I I ℂ) : Represents X (initial X) := by
  simp [Represents,initial]

/-- Update exactly two rows of a basis change. -/
def extendBasis (h : i ≠ j) (B : Matrix.unitaryGroup Bool ℂ) (U : Matrix.unitaryGroup I ℂ) :
    Run (Matrix.unitaryGroup I ℂ) :=
  let P := Givens.rows i j B.val U.val
  ⟨⟨P.value,by
    rw [show P.value = _ from Givens.rows_value h B.val U.val]
    exact (unitaryGroup I ℂ).mul_mem (embed h B).property U.property⟩,P.work⟩

theorem extendBasis_value (h : i ≠ j) (B : Matrix.unitaryGroup Bool ℂ)
    (U : Matrix.unitaryGroup I ℂ) :
    (extendBasis h B U).value.val = (embed h B).val * U.val :=
  Givens.rows_value h B.val U.val

/-- Conjugate transpose, with one real sign change per matrix entry. -/
def adjoint (X : Matrix I I ℂ) : Run (Matrix I I ℂ) := ⟨Xᴴ,Fintype.card I ^ 2⟩

/-- Rotate two rows and two columns using the row arithmetic, and
save the same changes to the left and right bases. -/
def rotate (h : i ≠ j) (F : Frame I) (L R : Matrix.unitaryGroup Bool ℂ) : Run (Frame I) :=
  (Givens.rows i j L.val F.current).bind fun Y =>
    (adjoint Y).bind fun Y' =>
      (Givens.rows i j R.val Y').bind fun Z =>
        (adjoint Z).bind fun Z' =>
          (extendBasis h L F.left).bind fun A =>
            (extendBasis h R F.right).bind fun B => ⟨⟨Z',A,B⟩,0⟩

theorem rotate_work (h : i ≠ j) (F : Frame I) (L R : Matrix.unitaryGroup Bool ℂ) :
    (rotate h F L R).work = 112 * Fintype.card I + 2 * Fintype.card I ^ 2 := by
  simp only [rotate,Run.bind,extendBasis,adjoint,Givens.rows_work]
  ring

theorem rotate_value (h : i ≠ j) (F : Frame I) (L R : Matrix.unitaryGroup Bool ℂ) :
    (rotate h F L R).value.current = (embed h L).val * F.current * (embed h R).valᴴ := by
  simp only [rotate,Run.bind,adjoint,Givens.rows_value h,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rfl

theorem preserve (h : i ≠ j) (L R : Matrix.unitaryGroup Bool ℂ) {X : Matrix I I ℂ}
    {F : Frame I} (hf : Represents X F) : Represents X (rotate h F L R).value := by
  rw [Represents,rotate_value,hf]
  simp only [rotate,Run.bind,extendBasis_value,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end Qatlib.Papers.QImagTime19.MainResults.JacobiIteration
