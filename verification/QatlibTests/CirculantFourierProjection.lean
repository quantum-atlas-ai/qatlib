/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.CirculantMath.FourierDiag.FrobeniusProjection
import Mathlib.Data.Matrix.Basis

/-! # Fourier projection and the translation phase on four cyclic coordinates -/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix Matrix.Norms.Frobenius BigOperators
open Qatlib.Foundations.CirculantMath.FourierDiag

namespace QatlibTests.CirculantFourierProjection

/-- An off-diagonal input with unequal entries along a wrapped diagonal. -/
private def input : Matrix (ZMod 4) (ZMod 4) ℂ :=
  Matrix.single 1 0 4

/-- The input is not circulant, since equal cyclic offsets have different entries. -/
example (c : ZMod 4 → ℂ) : Matrix.circulant c ≠ input := by
  intro h
  have h₁ := congrArg (fun M : Matrix (ZMod 4) (ZMod 4) ℂ => M 1 0) h
  have h₂ := congrArg (fun M : Matrix (ZMod 4) (ZMod 4) ℂ => M 0 3) h
  have offset : (0 : ZMod 4) - 3 = 1 := by decide
  have different : (1 : ZMod 4) ≠ 0 := by decide
  simp [input, Matrix.single_apply_same] at h₁
  simp [input, offset, different] at h₂
  rw [h₂] at h₁
  norm_num at h₁

/-- A single entry of size four averages to the unit cyclic shift. -/
private theorem projection_input : circulantProjection input = cyclicTranslation 1 := by
  ext i j
  change cyclicDiagonalMean input (i - j) = (Pi.single 1 1 : ZMod 4 → ℂ) (i - j)
  rw [cyclicDiagonalMean, Finset.sum_eq_single 0]
  · by_cases h : (1 : ZMod 4) = i - j
    · norm_num [input, Matrix.single_apply, Pi.single_apply, h, eq_comm]
    · simp [input, h, Ne.symm h]
  · intro a _ ha
    simp [input, Ne.symm ha]
  · simp

/-- The shift sits at the wrapped position in the last column. -/
example : circulantProjection input 0 3 = 1 := by
  rw [projection_input, cyclic_translation_apply,
    ite_eq_left (show (0 : ZMod 4) = 3 + 1 by decide)]

/-- The zero circulant has strictly larger Frobenius error. -/
example : ‖input - circulantProjection input‖ < ‖input‖ := by
  apply lt_of_not_ge
  intro h
  have heq := (circulant_projection_unique input (0 : ZMod 4 → ℂ)).mp (by simpa using h)
  have hentry := congrArg (fun M : Matrix (ZMod 4) (ZMod 4) ℂ => M 1 0) heq
  simp [projection_input, cyclic_translation_apply] at hentry

/-- At frequency one, the shift multiplies the Fourier column by the positive
quarter-turn phase. -/
example : ((cyclicFourier 4)ᴴ * circulantProjection input * cyclicFourier 4) 1 1 = Complex.I := by
  rw [projection_input, cyclic_translation_diagonalizes, Matrix.diagonal_apply_eq, one_mul]
  rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by norm_num, ZMod.stdAddChar_coe]
  calc
    _ = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) := by
      congr 1
      push_cast
      ring
    _ = _ := Complex.exp_pi_div_two_mul_I

end QatlibTests.CirculantFourierProjection
