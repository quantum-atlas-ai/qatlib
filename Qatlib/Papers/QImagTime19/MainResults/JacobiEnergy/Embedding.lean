/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy.Sum

@[expose] public section

/-!
# Two-sided rotations on a specified principal block
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
  (twoLevelMatrix twoLevel_pair_unitary)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
    {X Y : Matrix I I ℂ}

/-- The same ordering on both coordinates of the active block. -/
def block (X : Matrix I I ℂ) (i j : I) :=
  X.submatrix (fun b : Bool => if b then j else i) (fun b : Bool => if b then j else i)

/-- The two-level embedding used by the physical compiler. -/
def embed (h : i ≠ j) (B : Matrix.unitaryGroup Bool ℂ) : Matrix.unitaryGroup I ℂ :=
  ⟨twoLevelMatrix (.pair i j B.val),twoLevel_pair_unitary _ _ _ h B.property⟩

theorem left (h : i ≠ j) (B : Matrix.unitaryGroup Bool ℂ) (X : Matrix I I ℂ) :
    block ((embed h B).val * X) i j = B.val * block X i j := by
  rw [show (embed h B).val * X = _ from (Givens.rows_value h B.val X).symm]
  ext u v
  cases u <;> cases v <;>
    simp [block,Givens.rows,DenseElimination.tabulate,Givens.combine,Matrix.mul_apply,
      h.symm,add_comm]

omit [Fintype I] [DecidableEq I] in
theorem adjoint (X : Matrix I I ℂ) (i j : I) : block Xᴴ i j = (block X i j)ᴴ := rfl

theorem right (h : i ≠ j) (B : Matrix.unitaryGroup Bool ℂ) (X : Matrix I I ℂ) :
    block (X * (embed h B).valᴴ) i j = block X i j * B.valᴴ := by
  have he := congrArg Matrix.conjTranspose (left h B Xᴴ)
  rwa [←adjoint,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul,←adjoint,Matrix.conjTranspose_conjTranspose] at he

theorem outside (h : i ≠ j) (L R : Matrix.unitaryGroup Bool ℂ)
    (X : Matrix I I ℂ) (k : I) (hi : k ≠ i) (hj : k ≠ j) :
    ((embed h L).val * X * (embed h R).valᴴ) k k = X k k := by
  have aux (B : Matrix.unitaryGroup Bool ℂ) (Y : Matrix I I ℂ) :
      ((embed h B).val * Y) k k = Y k k := by
    rw [show (embed h B).val * Y = _ from (Givens.rows_value h B.val Y).symm]
    exact congrFun (Givens.rows_outside hi hj _ _) _
  rw [Matrix.mul_assoc,aux]
  have he := congrArg star (aux R Xᴴ)
  change ((embed h R).val * Xᴴ)ᴴ k k = Xᴴᴴ k k at he
  rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at he

end Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy
