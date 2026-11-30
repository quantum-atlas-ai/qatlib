/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ContourSim25.AiryDyn.CubicProjection
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.ContourSim25.AiryDyn

namespace QatlibTests.ContourSim25CubicProjection

/-- The first four terms of a matrix Taylor series retain only the constant and cubic terms. -/
theorem truncation_four (X : Matrix (Fin 2) (Fin 2) ℂ) (c : ℕ → ℂ) :
    let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
    (1 / 3 : ℂ) • ((∑ k ∈ Finset.range 4, c k • X ^ k) +
      (∑ k ∈ Finset.range 4, c k • (ω • X) ^ k) +
      (∑ k ∈ Finset.range 4, c k • ((ω ^ 2) • X) ^ k)) =
      c 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c 3 • X ^ 3 := by
  dsimp only
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  rw [cubic_average_truncation hω X (X ^ 3) rfl c 4]
  simp [Finset.sum_range_succ, show ¬3 ∣ (1 : ℕ) by decide,
    show ¬3 ∣ (2 : ℕ) by decide]

end QatlibTests.ContourSim25CubicProjection
