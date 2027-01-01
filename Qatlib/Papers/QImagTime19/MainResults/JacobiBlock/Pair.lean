/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiBlock.Columns
public import Qatlib.Papers.QImagTime19.MainResults.JacobiBlock.Diagonal
public import Qatlib.Papers.QImagTime19.MainResults.WindowProgram.Product
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A complete two-sided pivot for a complex two-by-two matrix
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

/-- Compute the Gram matrix, a right rotation, the transformed columns
and a left rotation. Both outputs are unitary, including at zero pivots. -/
def pivot (M : Matrix Bool Bool ℂ) :=
  (⟨Mᴴ,4⟩ : Run (Matrix Bool Bool ℂ)).bind fun D =>
    (AssembleFit.product D M).bind fun G =>
      (eigen G).bind fun R =>
        (WindowProgram.rightStar M R.val).bind fun Y =>
          (align Y).bind fun L =>
            (⟨(L,R),0⟩ : Run (Matrix.unitaryGroup Bool ℂ × Matrix.unitaryGroup Bool ℂ))

theorem pivot_work (M : Matrix Bool Bool ℂ) : (pivot M).work ≤ 198 := by
  simp only [pivot,Run.bind,AssembleFit.product_work,WindowProgram.rightStar_work,
    Fintype.card_bool,WindowProgram.scalarCost]
  have he := eigen_work (AssembleFit.product Mᴴ M).value
  have ha := align_work (WindowProgram.rightStar M
    (eigen (AssembleFit.product Mᴴ M).value).value.val).value
  omega

theorem pivot_correct (M : Matrix Bool Bool ℂ) :
    let p := (pivot M).value
    let Y := p.1.val * M * p.2.valᴴ
    Y true false = 0 ∧ Y false true = 0 := by
  let R := (eigen (Mᴴ * M)).value.val
  have hY : ((M * Rᴴ)ᴴ * (M * Rᴴ)) true false = 0 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ←Matrix.mul_assoc,Matrix.mul_assoc R Mᴴ]
    exact eigen_correct (Matrix.isHermitian_conjTranspose_mul_self M)
  simp only [pivot,Run.bind,AssembleFit.product_value,WindowProgram.rightStar_value,Matrix.mul_assoc]
  exact align_correct _ hY

end Qatlib.Papers.QImagTime19.MainResults.JacobiBlock
