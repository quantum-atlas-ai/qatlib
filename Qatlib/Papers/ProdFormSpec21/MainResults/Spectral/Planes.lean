/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Density
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two equal-rank planes for testing the argument in Appendix D
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}


/-- The first coordinate plane in four dimensions. -/
def firstPlane : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0; 0,1,0,0; 0,0,0,0; 0,0,0,0]

/-- The graph of the identity from the first coordinate plane
to its orthogonal complement. -/
def secondPlane : Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2:ℂ) • !![1,0,1,0; 0,1,0,1; 1,0,1,0; 0,1,0,1]

/-- A projector factoring through a two-dimensional space with
a one-sided inverse has rank exactly two. -/
theorem rank_two (X : Matrix (Fin 4) (Fin 2) ℂ) (Y : Matrix (Fin 2) (Fin 4) ℂ)
    (h : Y*X = 1) : (X*Y).rank = 2 := by
  have hu := (rank_mul_le_left X Y).trans (rank_le_width X)
  have he : Y*(X*Y)*X = 1 := by rw [← Matrix.mul_assoc,h,Matrix.one_mul,h]
  have hl := (rank_mul_le_left (Y*(X*Y)) X).trans (rank_mul_le_right Y (X*Y))
  rw [he,rank_one,Fintype.card_fin] at hl
  exact hu.antisymm hl

/-- The first example is an orthogonal projector of rank two. -/
theorem first_facts : Projector firstPlane ∧ firstPlane.rank = 2 := by
  let X : Matrix (Fin 4) (Fin 2) ℂ := !![1,0;0,1;0,0;0,0]
  have hx : Xᴴ*X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X,Matrix.mul_apply,Fin.sum_univ_succ,one_apply]
  have he : firstPlane = X*Xᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [firstPlane,X,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [he]
  refine ⟨⟨?_,?_⟩,rank_two _ _ hx⟩
  · show (X*Xᴴ)ᴴ = X*Xᴴ
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc X Xᴴ,← Matrix.mul_assoc Xᴴ X Xᴴ,hx,Matrix.one_mul]

/-- The second example is an orthogonal projector of rank two. -/
theorem second_facts : Projector secondPlane ∧ secondPlane.rank = 2 := by
  let X : Matrix (Fin 4) (Fin 2) ℂ := !![1,0;0,1;1,0;0,1]
  let Y := (1/2:ℂ) • Xᴴ
  have hx : Y*X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Y,X,Matrix.mul_apply,Fin.sum_univ_succ,one_apply]
  have he : secondPlane = X*Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [secondPlane,Y,X,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [he]
  refine ⟨⟨?_,?_⟩,rank_two _ _ hx⟩
  · show (X*Y)ᴴ = X*Y
    unfold Y
    rw [Matrix.mul_smul,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp
  rw [Matrix.mul_assoc X Y,← Matrix.mul_assoc Y X Y,hx,Matrix.one_mul]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
