/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SpaceBounded.QuantumLogspaceInversion
import Mathlib.Tactic.NormNum

namespace QatlibTests.QuantumLogspaceInversion

open Matrix Qatlib.Concepts.SpaceBounded.QuantumLogspaceInversion
open Qatlib.Concepts.QsvtCore.LinearSystems
open scoped Matrix.Norms.L2Operator

example : compiledWorkQubits 3 = 5 := rfl

example : Fintype.card (Bool × (Bool × Fin 5)) ≤ 2 ^ (3 + compiledWorkQubits 0) :=
  compiled_card_le (Fin 5) (data := 3) (blockWork := 0) (by decide)

example : ‖normalReciprocal 2 (1 / 10) (Complex.I / 2) - (Complex.I / 2)⁻¹‖ ≤ 1 / 5 := by
  have hn : ‖Complex.I / 2‖ = (1 : ℝ) / 2 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  have h := normalReciprocal_error 2 (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (Complex.I / 2) (by rw [hn]; norm_num) (by rw [hn]; norm_num)
  norm_num at h ⊢
  exact h

example (U : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖spectralMatrix U (fun _ =>
        Complex.ofReal ((nearOptimalReciprocalPolynomial 2 (1 / 10)).eval (1 / 2))) -
      spectralMatrix U (fun _ => (2 : ℂ))‖ ≤ 1 / 5 := by
  have h := positive_inverse_error U (fun _ => 1 / 2) 2 (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by intro i; norm_num)
  norm_num at h ⊢
  exact h

end QatlibTests.QuantumLogspaceInversion
