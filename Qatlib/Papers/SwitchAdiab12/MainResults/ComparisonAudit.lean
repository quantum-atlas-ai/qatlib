/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Weights

@[expose] public section

/-!
# Numerical comparisons in the proof of Lemma III.1

These statements check intermediate comparisons in the fixed v3 text of
[ElgartHagedorn2012SwitchAdiab, pp. 12–13 and 17]. The operator bound is
treated separately using differentiated projection equations. All common
positive factors are cancelled before testing a comparison.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.ComparisonAudit

open Finset Weights

/-- At derivative order one the shifted triple sum in (III.12) strictly exceeds
the proposed weight for every shift n, owing to its two outer summands. -/
theorem triple_exceeds (α : ℝ) (n : ℕ) :
    growth (2 * α) (1 + 3 * (n + 1)) <
      ∑ i ∈ range (1 + 1), ∑ j ∈ range (1 - i + 1),
        ((Nat.factorial 1 : ℝ) /
          (i.factorial * j.factorial * (1 - i - j).factorial : ℝ)) *
        growth (2 * α) i * growth (2 * α) (j + 3 * (n + 1)) *
        growth (2 * α) (1 - i - j) := by
  have hone : growth (2 * α) 1 = 1 := by simp [growth]
  norm_num [sum_range_succ, hone]
  linarith [growth_pos (2 * α) (3 * (n + 1))]

/-- With C, R and g all one, the last scalar comparisons in (III.13) and
(III.14) reverse at the admissible exponents 7/6 and 5/4 respectively. -/
theorem small_orders :
    0.02 * ((1 : ℝ) / 10.3 ^ 2 * (2 * (3 : ℝ) ^ (2 * (7 / 6 : ℝ))) ^ 3) < 4 * 2 ∧
      0.001 * ((1 : ℝ) / 10.3 ^ 2 * (2 * (4 : ℝ) ^ (2 * (5 / 4 : ℝ))) ^ 4) <
        2 ^ 5 * (2 : ℝ) ^ (2 * (5 / 4 : ℝ)) * 2 ^ 2 := by
  constructor
  · rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      show (2 * (7 / 6 : ℝ)) * (↑(3 : ℕ) : ℝ) = ↑(7 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  · have h : 2 ≤ (2 : ℝ) ^ (2 * (5 / 4 : ℝ)) :=
      Real.self_le_rpow_of_one_le (by norm_num) (by norm_num)
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4),
      show (2 * (5 / 4 : ℝ)) * (↑(4 : ℕ) : ℝ) = ↑(10 : ℕ) by norm_num, Real.rpow_natCast]
    linarith

/-- At k = 0 and n = 1 the sum in (III.15) has just its central term.
It exceeds the claimed factor 0.3 times that same weight. -/
theorem fourth_factor (α : ℝ) :
    0.3 * growth (2 * α) 4 <
      ∑ i ∈ range 1, ∑ j ∈ range (0 - i + 1), ∑ l ∈ range (0 - i - j + 1),
      ((Nat.factorial 0 : ℝ) /
        (i.factorial * j.factorial * l.factorial * (0 - i - j - l).factorial : ℝ)) *
        growth α i * growth α j * growth (2 * α) (l + 1 + 3 * 1) *
        growth α (0 - i - j - l) := by
  norm_num [sum_range_succ]
  linarith [growth_pos (2 * α) 4]

/-- The last geometric denominator in the proof of Corollary V.3 on page 17
is negative for α above one. The denominator in (V.9) itself is positive. -/
theorem geometric_sign (α : ℝ) (hα : 1 < α) :
    1 - (4 : ℝ) ^ (-(1 - α)) < 0 ∧ 0 < 1 - (4 : ℝ) ^ (-(α - 1)) := by
  exact ⟨sub_neg.mpr (Real.one_lt_rpow (by norm_num) (by linarith)),
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))⟩

end Qatlib.Papers.SwitchAdiab12.MainResults.ComparisonAudit
