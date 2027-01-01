/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Outer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The opposite well and the negative half-line

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- On the far side of the central region the linear tilt alone
excludes small energy, including at the reflected stationary scale. -/
theorem Well.opposite (h : Well a t) (hx : x ≤ -t/3) :
    0.39*(2.4*t) ≤ quartic a x-quartic a t := by
  have ht := h.1
  have hv : 4*t/3 ≤ t-x := by linarith
  have hu := pow_le_pow_left₀ (by positivity) hv 2
  rw [sub_sq_comm] at hu
  rw [h.factor]
  have ha := mul_le_mul_of_nonneg_left hu h.positive.le
  have hb := mul_le_mul_of_nonneg_left rates.2.2.2.2.1 ht.le
  have hc := congrArg (t * ·) h.2
  have hd := mul_nonneg (mul_nonneg fourth_positive.le (sq_nonneg (x+t))) (sq_nonneg (x-t))
  linarith only [ha,hb,hc,hd,ht]

/-- The quartic residual lifts the entire middle region above the
common target. -/
theorem Well.middle (h : Well a t) (ht : 2.5 ≤ t) (hl : -t/3 ≤ x)
    (hu : x ≤ 0.85*t) : 0.39*(2.4*t) ≤ quartic a x-quartic a t := by
  have hx : 0.27*t^2 ≤ t^2-x^2 := by
    have hp : 0 ≤ 0.85*t+x := by linarith
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hu),sq_nonneg t]
  have hv := pow_le_pow_left₀ (by positivity) hx 2
  have hw := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) ht 3) h.1.le
  have hy := mul_le_mul_of_nonneg_right rates.2.2.1 (sq_nonneg (t^2-x^2))
  rw [h.factor]
  linarith only [hv,hw,hy,h.1,mul_nonneg h.positive.le (sq_nonneg (x-t))]

/-- On the remaining side the quadratic coefficient is large enough
even without the residual tilt. -/
theorem Well.near (h : Well a t) (hx : 0.85*t ≤ x) :
    (2.4*t)^2*(x-t)^2 ≤ quartic a x-quartic a t := by
  rw [h.factor]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ht := h.1
  have hu : 1.85*t ≤ x+t := by linarith
  have hv := pow_le_pow_left₀ (by positivity) hu 2
  linarith only [hv,sq_nonneg t,h.positive,
    mul_le_mul_of_nonneg_right rates.2.2.1 (sq_nonneg (x+t))]

/-- A single pin suffices on this asymmetric double well. -/
theorem Well.left_lower (h : Well a t) (ht : 2.5 ≤ t) :
    Truncated a t (0.39*(2.4*t)) ((2.4*t)^2) := by
  intro x
  rcases le_total x (-t/3) with hx|hx
  · exact (min_le_left _ _).trans (h.opposite hx)
  rcases le_total x (0.85*t) with hy|hy
  · exact (min_le_left _ _).trans (h.middle ht hx hy)
  exact (min_le_right _ _).trans (h.near hy)

/-- A uniform gap bound on the negative half-line a ≤ −22. -/
theorem left_gap (ha : a ≤ -22) : 0.6 ≤ separation a := by
  obtain ⟨t,h⟩ := well_exists a
  have ht := h.far ha
  exact outer_gap (by linarith : 6 ≤ 2.4*t) (h.left_lower ht) (h.left_upper ht)

/-- Bounds on the finite central interval suffice for a bound on the
leading coefficient of the physical minimum. -/
theorem compact_reduction (hL : L ≤ 0.6)
    (h : ∀ a ∈ Set.Icc (-22:ℝ) 36, L ≤ separation a) : L ≤ leading := by
  apply leading_lower
  intro a
  rcases le_total a (-22) with ha|ha
  · exact hL.trans (left_gap ha)
  rcases le_total 36 a with hb|hb
  · exact hL.trans (right_gap hb)
  exact h a ⟨ha,hb⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
