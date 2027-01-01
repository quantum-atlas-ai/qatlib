/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unique physical displacement obeys a quartic
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Triple ActionRate

variable {q : ℕ} {s a b x θ φ : ℝ}

/-- Eliminating the common energy and time leaves a scalar quartic. -/
def equation (e d : ℝ) := 6*d^4+(8-8*e)*d^3+(3-26*e+2*e^2)*d^2-
  (20*e-2*e^2)*d-(4*e-e^2)

/-- Recover the sum from the displacement. -/
def center (e d : ℝ) := (2+e-d)/2

/-- Recover the product from the displacement. -/
def product (e d : ℝ) := (1-center e d)/(2*d+1)*d^2

/-- The physical displacement is strictly positive because the lower
of the two contact heights is on the left. -/
theorem shift_pos (hq : 3 ≤ q) (h : Wells q s θ φ) :
    0 < shift (shape q) (weight θ) (weight φ) := by
  unfold shift shape
  linarith only [(epsilon_range hq).1,sum_lt_one hq h]

private theorem eliminate {e d w v z : ℝ} (hd : 0 < d)
    (hw : d = 2+e-2*w) (hz : z*(2*d+1) = 1-w) (hv : v = z*d^2)
    (hs : 2*(2+e)-3-(2+e)*w+w^2-v = 2*z*(v+(2+e-w)*d)) :
    w = center e d ∧ v = product e d ∧ equation e d = 0 := by
  have hm : 0 < 2*d+1 := by positivity
  have h₁ : w = center e d := by unfold center; linarith only [hw]
  have h₂ : z = (1-center e d)/(2*d+1) := (eq_div_iff hm.ne').mpr (h₁ ▸ hz)
  refine ⟨h₁,by rw [hv,h₂,product],?_⟩
  rw [hv,h₁,h₂] at hs
  unfold center at hs
  unfold equation
  field_simp at hs
  linarith only [hs]

/-- No root selection is assumed. Every pair of physical wells gives
a positive root of the displayed quartic and the prescribed sum and product. -/
theorem reduction (hq : 3 ≤ q) (h : Wells q s θ φ) :
    let d := shift (shape q) (weight θ) (weight φ)
    weight θ+weight φ = center (epsilon q) d ∧
    weight θ*weight φ = product (epsilon q) d ∧ equation (epsilon q) d = 0 := by
  have hab := (locations h).2.2
  have ha := contact h.1 h.2.2.2.1.scaled
  have hb := contact h.1 h.2.2.2.2.scaled
  have he := ratios hq s
  have hp := leading hq h.1
  exact eliminate (shift_pos hq h) rfl (tilt_eq hab ha hb he hp) (product_eq hab ha hb he hp)
    (span_eq hab ha hb he hp)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
