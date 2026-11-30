/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ContourMatFun21.MainResults.InverseRecovery
import Mathlib.Tactic.NormNum

/-! Strict consumers check the off-diagonal orientation with an imaginary eigenvalue. -/

set_option warningAsError true

open Matrix
open Qatlib.Papers.ContourMatFun21.MainResults

namespace QatlibTests.ContourMatFun21InverseRecovery

/-- The scalar matrix with entry `i`. -/
private def a : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => Complex.I

/-- Its inverse has entry `-i`. -/
private def b : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => -Complex.I

/-- The two scalar matrices multiply to the identity. -/
private theorem ab : a * b = 1 := by
  ext i j : 1
  have h : i = j := Subsingleton.elim _ _
  simp [Matrix.mul_apply, Matrix.one_apply, a, b, h, Complex.I_mul_I]

example : (extendedMatrix a)⁻¹ (0, 1) (0, 0) = -Complex.I := by
  rw [extended_inverse_of_mul_eq_one a b ab]
  simp [extendedMatrix, Qatlib.Foundations.PureStateMath.tensorGate_apply, ket01, ket10, b]

end QatlibTests.ContourMatFun21InverseRecovery
