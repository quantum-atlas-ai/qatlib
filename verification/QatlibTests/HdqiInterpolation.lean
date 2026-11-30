/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HamDecodedQI25.MainResults.SignedSpectrumInterpolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.HamDecodedQI25.MainResults

namespace QatlibTests.HdqiInterpolation

example : ∃ p : Polynomial ℝ, p.degree ≤ (2 : WithBot ℕ) ∧
    p.eval 2 ^ 2 = 5 ∧ p.eval 0 ^ 2 = 1 ∧ p.eval (-2) ^ 2 = 5 := by
  obtain ⟨p, hdeg, hgrid⟩ :=
    exists_polynomial_square_on_signed_grid 2 (fun x => x ^ 2 + 1) (fun _ => by positivity)
  refine ⟨p, hdeg, ?_, ?_, ?_⟩
  · convert hgrid (0 : Fin 3) using 1 <;> norm_num [signedEnergyNode]
  · simpa [signedEnergyNode] using hgrid (1 : Fin 3)
  · convert hgrid (2 : Fin 3) using 1 <;> norm_num [signedEnergyNode]

private def oneNegative (i : Fin 2) : Bool := decide (i = 0)

example : (∑ i, if oneNegative i then (-1 : ℝ) else 1) = signedEnergyNode 2 1 := by
  norm_num [oneNegative, Fin.sum_univ_two, signedEnergyNode]

private noncomputable def target (x : ℝ) : ℝ := by
  classical
  exact if x = 1 then -1 else x ^ 2 + 1

example : target 1 = -1 ∧
    ∃ p : Polynomial ℝ, p.degree ≤ (2 : WithBot ℕ) ∧
      ∀ k : Fin 3, p.eval (signedEnergyNode 2 k) ^ 2 = target (signedEnergyNode 2 k) := by
  constructor
  · simp [target]
  · apply exists_polynomial_square_on_signed_grid 2 target
    intro k
    fin_cases k <;> norm_num [target, signedEnergyNode]

example : ∃ p : Polynomial ℝ, p.degree ≤ ((1 : ℕ) : WithBot ℕ) ∧
    (Matrix.diagonal (fun b : Bool => p.eval (if b then -1 else 1))) ^ 2 =
      Matrix.diagonal (fun b : Bool => ((if b then -1 else 1) + 1 : ℝ) ^ 2) := by
  simpa only [Fin.sum_univ_one] using
    exists_diagonal_polynomial_square 1 (fun b : Bool => fun _ => b)
      (fun x => (x + 1) ^ 2) (fun x => sq_nonneg (x + 1))

end QatlibTests.HdqiInterpolation
