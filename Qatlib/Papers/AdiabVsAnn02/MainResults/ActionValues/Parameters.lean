/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Scaling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Algebraic parameters determined by the two tangencies
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

/-- Dimensionless displacement derived from the sum of the two weights. -/
def shift (c a b : ℝ) := c-2*(a+b)

/-- Squared slope divided by one plus the squared slope. -/
def tilt (P : Cubic) (a b : ℝ) := P.secant a b^2/(P.secant a b^2+1)

variable {P : Cubic} {c a b : ℝ}

/-- The intercept is a multiple of the slope, with a multiplier
independent of the overall scale. -/
theorem offset_eq (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (h : Ratios P c) (hp : 0 < P.A) :
    P.offset a b = P.secant a b*shift c a b := by
  have he := (Cubic.tangency hab ha hb).1
  rw [Cubic.bend,h.1] at he
  apply mul_left_cancel₀ hp.ne'
  unfold shift
  linarith only [he]

/-- First constraint on the sum and displacement. -/
theorem tilt_eq (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (h : Ratios P c) (hp : 0 < P.A) :
    tilt P a b*(2*shift c a b+1) = 1-(a+b) := by
  have he := (Cubic.identities hab ha hb).1
  rw [offset_eq hab ha hb h hp] at he
  unfold tilt
  have hz : 0 < P.secant a b^2+1 := by positivity
  field_simp
  linarith only [he]

/-- Once the shift is known, the product follows. -/
theorem product_eq (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (h : Ratios P c) (hp : 0 < P.A) :
    a*b = tilt P a b*shift c a b^2 := by
  have he := (Cubic.identities hab ha hb).2
  rw [offset_eq hab ha hb h hp] at he
  unfold tilt
  have hz : 0 < P.secant a b^2+1 := by positivity
  field_simp
  linarith only [he]

/-- The second-order term relates the last remaining coefficient
to the sum and product of the two weights. -/
theorem span_eq (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (h : Ratios P c) (hp : 0 < P.A) :
    span c a b = 2*tilt P a b*(a*b+(c-(a+b))*shift c a b) := by
  have he := (Cubic.tangency hab ha hb).2
  rw [offset_eq hab ha hb h hp,Cubic.bend,h.1] at he
  unfold tilt
  have hz : 0 < P.secant a b^2+1 := by positivity
  field_simp
  linear_combination span c a b * he -
    2 * P.secant a b * (a*b+(c-(a+b))*shift c a b) * (rescale_span h a b)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
