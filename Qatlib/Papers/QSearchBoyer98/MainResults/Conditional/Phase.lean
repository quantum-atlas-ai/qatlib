/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Window
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-sided phase control in the conditional tail
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

/-- At the first three uncapped windows after crossing, an increase of
the actual phase lowers its sine. -/
theorem first_arc (hs : scale p ≤ 0.41) (hl : 1 ≤ x) (hu : x ≤ 1.728) :
    sin (2*arc p x) ≤ sin (2*x) := by
  have hp : 0 < x := by linarith
  have hy := (bounds p hp).2
  have hh := (arc_error hs x).2
  rw [← Real.sin_pi_sub (2*arc p x),← Real.sin_pi_sub (2*x)]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_gt_d6]) (by linarith [Real.pi_lt_d6])
    (by linarith [(arc_bounds p hp).1])

/-- Beyond that interval the phase can move in either direction.
Use one Lipschitz estimate including both ceiling error and the
difference between the angle and its sine. -/
theorem later_arc {X : ℝ} (hs : scale p ≤ 0.41) (hl : 1 ≤ x) (hu : x ≤ X) :
    sin (2*arc p x) ≤ sin (2*X) + 2*(X-x) +
      (2*scale p+0.164*rounded p x*scale p) := by
  have hp : 0 < x := by linarith
  have hx := (arc_bounds p hp).1
  have hy := bounds p hp
  have hq := (arc_error hs x).1
  have hn := scale_pos p
  have h0 : 0 < rounded p x := hp.trans_le hy.1
  have h1 := mul_le_mul_of_nonneg_left hs (mul_pos h0 hn).le
  have h2 : |2*arc p x-2*X| ≤ 2*(X-x) + (2*scale p+0.164*rounded p x*scale p) := by
    rw [abs_le]
    constructor <;> linarith only [hx,hq,hy.2,h1,hu,mul_pos h0 hn,hn]
  have h := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le _ _).trans h2)
  linarith only [h]

/-- A flag selects the phase estimate. It has no effect on the
underlying process. -/
def Flag (X j : ℝ) : Prop := (X ≤ 1.728 ∧ j = 0) ∨ j = 1

theorem phase_bound {X j : ℝ} (hs : scale p ≤ 0.41) (hl : 1 ≤ x)
    (hu : x ≤ X) (hj : Flag X j) :
    sin (2*arc p x) ≤ sin (2*X)+2*(X-x)+
      j*(2*scale p+0.164*rounded p x*scale p) := by
  rcases hj with ⟨hh,rfl⟩|rfl
  · rw [zero_mul,add_zero]
    refine (first_arc hs hl (hu.trans hh)).trans ?_
    have he := Real.abs_sin_sub_sin_le (2*x) (2*X)
    rw [abs_of_nonpos (by linarith : 2*x-2*X ≤ 0)] at he
    linarith only [(le_abs_self _).trans he]
  rw [one_mul]
  exact later_arc hs hl hu

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
