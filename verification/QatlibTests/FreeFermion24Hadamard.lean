/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FreeFermion24.MainResults.HadamardEntry
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum

/-! A strict consumer tests the imaginary channel and scaled encoding error. -/

set_option warningAsError true

open Qatlib.Papers.FreeFermion24.MainResults

namespace QatlibTests.FreeFermion24Hadamard

example : hadamardZero Complex.I (1 : ℂ) Complex.I = 0 := by
  norm_num [hadamardZero, smul_eq_mul, Complex.I_mul_I]

example : reconstructEntry (1 / 2) 0 = Complex.I := by
  apply Complex.ext <;> norm_num [reconstructEntry]

example : ‖((2 : ℝ) : ℂ) * reconstructEntry (1 / 2) 0 - (2 * Complex.I + 1)‖ ≤ 1 := by
  have h := scaled_entry_error (1 / 2) 0 2 1 0 Complex.I (2 * Complex.I + 1)
    (by norm_num) (by norm_num)
    (by simp) (by norm_num)
  simpa only [mul_zero, add_zero] using h

end QatlibTests.FreeFermion24Hadamard
