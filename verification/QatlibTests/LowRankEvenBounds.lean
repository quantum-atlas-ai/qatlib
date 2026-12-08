module

import Qatlib.Papers.LowRankMatrix19.ParityBounds.EvenDividedDifference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option warningAsError true

open Polynomial
open Qatlib.Papers.LowRankMatrix19

private noncomputable def q : ℝ[X] := X - C (1 / 2)

example : q.divX.eval 0 = 1 := by
  rw [eval_divX_zero]
  norm_num [q]

example : |q.divX.eval 1| ≤ ((q.comp (X ^ 2)).natDegree : ℝ) ^ 2 := by
  have h (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |q.eval (x ^ 2)| ≤ 1 := by
    rw [q, eval_sub, eval_X, eval_C, abs_le]
    have hlo : 0 ≤ x + 1 := by linarith [hx.1]
    have hhi : 0 ≤ 1 - x := by linarith [hx.2]
    exact ⟨by nlinarith [sq_nonneg x], by nlinarith [mul_nonneg hlo hhi]⟩
  exact (evenParity_dividedDifference_bounds q h 1 ⟨zero_le_one, le_rfl⟩).2.2.1
