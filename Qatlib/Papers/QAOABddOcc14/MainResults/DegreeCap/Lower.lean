/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Joint.Corrected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite lower bounds when D counts all occurrences, as in the abstract
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap

variable {n : ℕ}

open Real (sqrt sin cos exp log)
open Joint (angle)

variable {d : ℕ}

/-- The quantity 1 minus half the square of the phase in (51), with
the body's excess-degree parameter d and the full degree d+1. -/
def base (d : ℕ) : ℝ := 1 - 1/(6*(d+1:ℝ))

/-- The base remains positive even at full degree one. -/
theorem base_pos (d : ℕ) : 0 < base d := by
  unfold base
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) d)]))

/-- The square of the printed phase using the full degree. -/
theorem angle_sq (d : ℕ) : angle (d+1) ^ 2 = 1 / (3 * (d+1:ℝ)) := by
  rw [angle,div_pow,div_pow,one_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (d+1)),Nat.cast_add,Nat.cast_one]
  field_simp

/-- The cosine keeps at least the quadratic lower approximation. -/
theorem cos_lower (d : ℕ) : base d ≤ cos (angle (d+1)) := by
  refine le_trans (le_of_eq ?_) Real.one_sub_sq_div_two_le_cos
  rw [base,angle_sq]
  field_simp
  ring

/-- The normalized sine admits the same lower bound. -/
theorem sin_lower (d : ℕ) : angle (d+1) * base d ≤ sin (angle (d+1)) := by
  have h : 0 < angle (d+1) := by unfold angle; positivity
  have he := Real.abs_sub_sin_le (angle (d+1))
  rw [abs_of_pos h] at he
  have hb : base d = 1 - angle (d+1)^2 / 2 := by rw [base,angle_sq]; field_simp; ring
  rw [hb]
  linarith only [(abs_le.mp he).2, pow_pos h 3]

/-- The loss of three in the cosine exponent offsets the finite-degree
correction and leaves a strictly positive margin. -/
theorem cushion (d : ℕ) : exp (-(1/2)) < base d ^ (3*d+1) := by
  have hp : 0 < 6*(d+1:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hl : -(1/(6*(d+1:ℝ)-1)) ≤ log (base d) := by
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (base_pos d))
    unfold base
    field_simp
    ring
  rw [← Real.log_lt_log_iff (Real.exp_pos _) (pow_pos (base_pos d) _),
    Real.log_exp,Real.log_pow]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  rw [mul_neg,neg_lt_neg_iff,← mul_div_assoc,div_lt_div_iff₀ hp (by norm_num)]
  push_cast
  linarith

end Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap
