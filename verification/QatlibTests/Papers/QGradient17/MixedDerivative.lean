/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QGradient17.ReadoutTools.MixedDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-! Strict consumer using a repeated derivative of the product of two sine functions. -/

set_option warningAsError true
open scoped ContDiff
open Qatlib.Papers.QGradient17.ReadoutTools

namespace QatlibTests.Papers.QGradient17.MixedDerivative

example :
    ‖iteratedFDeriv ℝ 2 (Real.sin * Real.sin) 0 (fun _ => 1)‖ ≤ 4 := by
  have h (j : ℕ) (_α : Fin j → Fin 1) :
      ‖iteratedFDeriv ℝ j Real.sin 0 (fun _ => 1)‖ ≤ (1 : ℝ) ^ j := by
    simpa [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Real.norm_eq_abs] using
      Real.abs_iteratedDeriv_sin_le_one j 0
  have hb := mixed_derivative_mul (fun _ : Fin 1 => (1 : ℝ)) 0 1 Real.sin Real.sin
    Real.contDiff_sin Real.contDiff_sin h h 2 (fun _ => 0)
  norm_num at hb ⊢
  exact hb

end QatlibTests.Papers.QGradient17.MixedDerivative
