/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedFive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Characteristic polynomial in the five physical classes

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

open Polynomial

/-- Normalization preserves the five-dimensional characteristic polynomial. -/
theorem similar (hm : 3 ≤ m) : (five m).charpoly = (quotient m).charpoly := by
  have he : five m = (change m * quotient m) * unscale m := by
    rw [← rescaled hm,Matrix.mul_assoc,(inverse hm).2,Matrix.mul_one]
  rw [he,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,(inverse hm).1,Matrix.one_mul]

/-- A single cofactor expansion, specialized to the four-row minors. -/
theorem four (M : Matrix (Fin 4) (Fin 4) (Polynomial ℂ)) :
    M.det = ∑ j : Fin 4, (-1:Polynomial ℂ)^j.val * M 0 j *
      (M.submatrix Fin.succ j.succAbove).det := Matrix.det_succ_row_zero _

/-- The factors correspond to the intra-clique difference and the even
and odd bridge equations. -/
theorem polynomial (m : ℕ) :
    (quotient m).charpoly = (X+1) *
      (X^2 - (C (m:ℂ)-1)*X - 1) * (X^2 - (C (m:ℂ)-3)*X - 2*C (m:ℂ) + 3) := by
  rw [Matrix.charpoly,Matrix.det_succ_row_zero]
  simp [four,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    Matrix.charmatrix_apply,quotient,Fin.succAbove,map_ofNat]
  ring

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
