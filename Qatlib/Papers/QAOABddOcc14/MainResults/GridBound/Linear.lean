/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Oscillation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.NegOnePow

@[expose] public section

/-!
# Constant and linear terms of odd Chebyshev polynomials
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Polynomial Polynomial.Chebyshev

variable {k : ℕ} {P : ℝ[X]}

/-- An odd Chebyshev polynomial vanishes at zero. -/
theorem constant_zero (hk : Odd k) : (T ℝ k).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero,T_eval_zero_of_odd]
  exact_mod_cast hk

/-- The magnitude of the linear term of an odd Chebyshev polynomial is k. -/
theorem linear_abs (hk : Odd k) : |(T ℝ k).coeff 1| = (k:ℝ) := by
  have h : (T ℝ k).coeff 1 = (derivative (T ℝ k)).coeff 0 := by
    simp [coeff_derivative]
  have he : Even ((k:ℤ)-1) := by
    obtain ⟨m,rfl⟩ := hk
    exact ⟨m,by push_cast;ring⟩
  rw [h,coeff_zero_eq_eval_zero,T_derivative_eq_U,eval_mul,eval_intCast,
    U_eval_zero_of_even ℝ he,abs_mul,← Int.cast_abs,← Int.cast_abs,Int.abs_negOnePow]
  simp

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
