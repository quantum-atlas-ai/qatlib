/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeNode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive comparison shape for the resonant ground energy

The tangent continuation avoids loss from a second difference
across the join. The finite radius will be the square root of
the number of bits.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

variable {R x : ℝ}

/-- A quadratic cap joined to its tangent line at distance R.
The test is applied to the absolute distance from the spike. -/
def shape (R x : ℝ) :=
  (1-32/R)*x+20-16/R^2*(max (R-x) 0)^2

/-- The closed expression inside the central window. -/
theorem cap (hR : 0 < R) (hx : x ≤ R) :
    shape R x = x+4-16/R^2*x^2 := by
  rw [shape,max_eq_left (sub_nonneg.mpr hx)]
  field_simp
  ring

/-- The outer tangent has slope at least a half. -/
theorem slope_lower (hR : 64 ≤ R) : 1/2 ≤ 1-32/R := by
  have hh : 0 < R := by linarith
  rw [le_sub_comm,div_le_iff₀ hh]
  linarith

/-- The test is everywhere positive on physical distances. -/
theorem shape_lower (hR : 64 ≤ R) (hx : 0 ≤ x) :
    x/2+4 ≤ shape R x := by
  have hh : 0 < R := by linarith
  have hb : max (R-x) 0 ≤ R := max_le (sub_le_self _ hx) hh.le
  have hu : 16/R^2*(max (R-x) 0)^2 ≤ 16 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hb 2)
      (show 0 ≤ 16/R^2 by positivity)).trans_eq
    field_simp
  unfold shape
  linarith only [hu,mul_le_mul_of_nonneg_right (slope_lower hR) hx]

private theorem square_tangent (u v : ℝ) :
    (max u 0)^2+2*max u 0*(v-u) ≤ (max v 0)^2 := by
  rcases le_total 0 u with h|h
  · rw [max_eq_left h]
    linarith only [sq_nonneg (max v 0-u),mul_le_mul_of_nonneg_left (le_max_left v 0) h]
  · rw [max_eq_right h]
    linarith only [sq_nonneg (max v 0)]

/-- Slope used for the supporting line at a given distance. -/
def slopeAt (R x : ℝ) := (1-32/R)+32/R^2*max (R-x) 0

/-- The supporting inequality works even for steps that straddle
the join between the quadratic cap and its linear extension. -/
theorem tangent (R x y : ℝ) :
    slopeAt R x*(x-y) ≤ shape R x-shape R y := by
  unfold shape slopeAt
  have h := mul_le_mul_of_nonneg_left (square_tangent (R-x) (R-y))
    (show 0 ≤ 16/R^2 by positivity)
  rw [show (32:ℝ)/R^2=2*(16/R^2) by ring]
  linarith only [h]

/-- In the far region the supporting line covers all but an
inverse-radius fraction of the value of the test. -/
theorem far (hR : 64 ≤ R) (hx : 0 ≤ x) (hh : R ≤ x+1) :
    (1-40/R)*shape R x ≤ slopeAt R x*x := by
  have hp : 0 < R := by linarith
  have hu : 20 ≤ 40/R*shape R x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith [shape_lower hR hx]
  have hl : 0 ≤ 32/R^2*max (R-x) 0*x := by positivity
  have hb : 0 ≤ 16/R^2*(max (R-x) 0)^2 := by positivity
  unfold shape slopeAt at *
  linarith only [hu,hl,hb]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
