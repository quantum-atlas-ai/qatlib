/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.MatrixAlgebra.SchurComplement.BoundaryEnergy
import Qatlib.Foundations.MatrixAlgebra.SchurComplement.RestrictedRowGram
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Singular Schur elimination regression

A real Gram example has a nonzero coupling and a singular, nonzero pivot.
A complex example checks that elimination of duplicate rows keeps the true
nullspace direction and preserves its nonzero Gram contribution.
-/

namespace QatlibTests.SchurBoundaryEnergy

open Matrix
open Qatlib.Foundations.MatrixAlgebra.SchurComplement

set_option autoImplicit false
set_option warningAsError true

/-- A real Gram factor with two identical discarded rows. -/
private def realRows : Matrix (Fin 1 ⊕ Fin 2) (Fin 2) ℝ :=
  fun i => Sum.elim (fun _ => ![1, 2]) (fun _ => ![1, 0]) i

/-- The retained one-dimensional Gram block. -/
private def realA : Matrix (Fin 1) (Fin 1) ℝ := !![5]

/-- The nonzero coupling to the repeated rows. -/
private def realB : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

/-- The nonzero rank-one Gram pivot. -/
private def realD : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

/-- The literal real block matrix is positive semidefinite by its explicit Gram factor. -/
private theorem realBlocks_posSemidef : (fromBlocks realA realB realBᴴ realD).PosSemidef := by
  have heq : realRows * realRowsᴴ = fromBlocks realA realB realBᴴ realD := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [realRows, realA, realB, realD, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← heq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

example : realD.det = 0 ∧ realB 0 0 = 1 ∧ realD 0 0 = 1 := by
  norm_num [realD, realB, Matrix.det_fin_two]

example : LinearMap.range realBᴴ.mulVecLin ≤ LinearMap.range realD.mulVecLin :=
  range_adjoint_le_range_pivot realBlocks_posSemidef

example : (generalizedSchur realA realB realBᴴ realD).PosSemidef :=
  posSemidef_generalizedSchur realBlocks_posSemidef

example :
    IsLeast
      (Set.range fun y : Fin 2 → ℝ =>
        RCLike.re (star (Sum.elim ![1] y) ⬝ᵥ
          (fromBlocks realA realB realBᴴ realD *ᵥ Sum.elim ![1] y)))
      (RCLike.re (star ![1] ⬝ᵥ (generalizedSchur realA realB realBᴴ realD *ᵥ ![1]))) :=
  schur_energy_is_minimum realBlocks_posSemidef ![1]

/-- The nonzero retained row has a phase on the coordinate eliminated by the pivot. -/
private def complexX : Matrix (Fin 1) (Fin 2) ℂ := !![Complex.I, 2]

/-- The eliminated rows agree and test only the first coordinate. -/
private def complexY : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 0]

/-- The true nullspace projection keeps the second column and kills the first. -/
private theorem complex_projection :
    rowKernelProjection complexY = !![0, 0; 0, 1] := by
  have h₀ : complexYᴴ *ᵥ ![1, 0] = ![1, 0] := by
    funext i
    fin_cases i <;> norm_num [complexY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hkill : rowKernelProjection complexY *ᵥ ![1, 0] = 0 := by
    rw [← h₀, mulVec_mulVec, rowKernelProjection_mul_adjoint, zero_mulVec]
  have hfix : rowKernelProjection complexY *ᵥ ![0, 1] = ![0, 1] := by
    apply (rowKernelProjection_mulVec_eq_self_iff _ _).mpr
    funext i
    fin_cases i <;> norm_num [complexY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  apply Matrix.ext
  intro i j
  fin_cases j
  · have h := congrFun hkill i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · have h := congrFun hfix i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

example :
    generalizedSchur (complexX * complexXᴴ) (complexX * complexYᴴ)
      (complexY * complexXᴴ) (complexY * complexYᴴ) = !![4] := by
  rw [generalizedSchur_rowGram, complex_projection]
  apply Matrix.ext
  intro i j
  fin_cases i
  fin_cases j
  norm_num [complexX, Matrix.mul_apply, Fin.sum_univ_two]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    change star (2 : ℂ) = 2
    calc
      star (2 : ℂ) = star (1 + 1 : ℂ) := congrArg star (by norm_num)
      _ = 2 := by rw [star_add, star_one]; norm_num
  rw [htwo]
  norm_num

end QatlibTests.SchurBoundaryEnergy
