/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AndersonLoc09.MainResults.AntiCrossing
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# Complex two-level avoided crossing

The Hermitian matrix described before Eq. (1) of [AltshulerKroviRoland2010]
has a characteristic polynomial depending on the squared coupling modulus.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Papers.AndersonLoc09.MainResults

namespace Qatlib.Papers.AndersonLoc09.MainResults

/-- The source Hermitian restriction with its actual complex off-diagonal entry. -/
def complexCrossing (E₁ E₂ : ℝ) (V : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(E₁ : ℂ), V; starRingEnd ℂ V, (E₂ : ℂ)]

/-- Its characteristic determinant at a real energy uses the full coupling modulus. -/
theorem complex_crossing_det (E₁ E₂ z : ℝ) (V : ℂ) :
    (complexCrossing E₁ E₂ V - Matrix.scalar (Fin 2) (z : ℂ)).det =
      ((twoLevel E₁ E₂ ‖V‖ - Matrix.scalar (Fin 2) z).det : ℝ) := by
  have h : complexCrossing E₁ E₂ V - Matrix.scalar (Fin 2) (z : ℂ)
        = !![(E₁ : ℂ) - z, V; starRingEnd ℂ V, (E₂ : ℂ) - z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexCrossing, Matrix.scalar_apply]
  rw [h, Matrix.det_fin_two_of, twoLevel_det_sub, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_sub, Complex.mul_conj, Complex.sq_norm]

/-- The two real characteristic roots of the actual complex restriction
have the corrected gap with a coefficient of four under the radical. -/
theorem complex_crossing_roots (E₁ E₂ : ℝ) (V : ℂ) :
    let lo := lowerEigen E₁ E₂ ‖V‖
    let hi := upperEigen E₁ E₂ ‖V‖
    (complexCrossing E₁ E₂ V - Matrix.scalar (Fin 2) (lo : ℂ)).det = 0 ∧
      (complexCrossing E₁ E₂ V - Matrix.scalar (Fin 2) (hi : ℂ)).det = 0 ∧
      hi - lo = Real.sqrt ((E₁-E₂)^2 + 4 * ‖V‖^2) := by
  refine ⟨?_, ?_, eigen_gap E₁ E₂ ‖V‖⟩
  · rw [complex_crossing_det, lowerEigen_charpoly, Complex.ofReal_zero]
  · rw [complex_crossing_det, upperEigen_charpoly, Complex.ofReal_zero]

end Qatlib.Papers.AndersonLoc09.MainResults
