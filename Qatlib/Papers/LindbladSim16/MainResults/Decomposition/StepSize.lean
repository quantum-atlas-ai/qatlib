/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Lists
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact tuning for a quarter of the success parameter

The stable quadratic root follows from Eq. (68). The expression printed
in Eq. (70) gives a different value already on one identity term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Decomposition

namespace Tuning

/-- Reciprocal success parameter of Eq. (68), with scale s and
Hamiltonian mass h. -/
def denominator (s h t : ℝ) := 1 + 2*t*s + (t*((s+h)/2))^2

/-- Rationalized positive root for a prescribed denominator y > 1. -/
def solve (s h y : ℝ) :=
  (y-1)/(s + Real.sqrt (s^2 + ((s+h)/2)^2*(y-1)))

/-- Literal right side of Eq. (70), using y for the positive nth root of four. -/
def printed (s h y : ℝ) :=
  (-1 + Real.sqrt (1 + (1/2 + h/(2*s))*(y-1))) / ((1/2)*(s+h)^2)

theorem solve_pos {s h y : ℝ} (hs : 0 < s) (hy : 1 < y) : 0 < solve s h y :=
  div_pos (sub_pos.mpr hy) (add_pos_of_pos_of_nonneg hs (Real.sqrt_nonneg _))

theorem solve_eq {s h y : ℝ} (hs : 0 < s) (hy : 1 < y) :
    denominator s h (solve s h y) = y := by
  let z := Real.sqrt (s^2 + ((s+h)/2)^2*(y-1))
  have he : z^2 = s^2 + ((s+h)/2)^2*(y-1) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy.le)))
  have hz : 0 < s+z := add_pos_of_pos_of_nonneg hs (Real.sqrt_nonneg _)
  change 1 + 2*((y-1)/(s+z))*s + ((y-1)/(s+z)*((s+h)/2))^2 = y
  field_simp
  linarith only [congrArg (fun a : ℝ => (y-1)*a) he]

theorem denominator_lt {s h a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a < b) :
    denominator s h a < denominator s h b := by
  rw [denominator,denominator,mul_pow,mul_pow]
  exact add_lt_add_of_lt_of_le
    (add_lt_add_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hab zero_lt_two) hs) _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab.le _) (sq_nonneg _))

/-- Uniqueness of the nonnegative solution. -/
theorem unique {s h y t : ℝ} (hs : 0 < s) (hy : 1 < y) (ht : 0 ≤ t)
    (he : denominator s h t = y) : t = solve s h y := by
  have hg := solve_eq (h := h) hs hy
  rcases lt_trichotomy t (solve s h y) with hlt|heq|hgt
  · exact False.elim ((ne_of_lt (denominator_lt hs ht hlt)) (he.trans hg.symm))
  · exact heq
  · exact False.elim ((ne_of_lt (denominator_lt hs (solve_pos hs hy).le hgt))
      (hg.trans he.symm))

/-- One unit identity term and one iteration require step 1. The
printed step is 1/2 and gives success parameter 4/9. -/
theorem equation70_false :
    printed 1 1 4 = 1/2 ∧ 1 / denominator 1 1 (printed 1 1 4) = 4/9 ∧
    solve 1 1 4 = 1 ∧ 1 / denominator 1 1 (solve 1 1 4) = 1/4 := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq zero_le_two]
  norm_num [printed,solve,denominator,hs]

end Tuning

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
