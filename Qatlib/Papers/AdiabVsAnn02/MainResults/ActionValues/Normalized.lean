/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Scaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A dimensionless expression for the action
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Triple ActionRate

/-- Closed form independent of the overall energy scale and switching time. -/
def answer (c a b : ℝ) :=
  2*(root c a b b-root c a b a)+(c-1/2)*log (along c a b b/along c a b a)
    +(1/2)*log (across c a b b/across c a b a)

variable {P : Cubic} {c a b : ℝ} {q : ℕ} {s θ φ : ℝ}

/-- Remove the leading coefficient from the first logarithm argument. -/
theorem rescale_long (h : Ratios P c) (hp : 0 < P.A) (a b x : ℝ) :
    P.long a b x = P.A*along c a b x := by
  rw [Cubic.long,rescale_radius h hp,rescale_axis h,along,mul_add]

/-- Remove its square from the second argument. -/
theorem rescale_short (h : Ratios P c) (hp : 0 < P.A) (a b x : ℝ) :
    P.short a b x = P.A^2*across c a b x := by
  rw [Cubic.short,Cubic.mixed,rescale_radius h hp,rescale_radius h hp,
    rescale_axis h,rescale_axis h,rescale_span h,across]
  ring

/-- The two constant factors cancel in the endpoint subtraction. -/
theorem rescale_result (hab : a < b) (hb : b < 1) (h : Ratios P c)
    (hp : 0 < P.A) (hk : 0 < P.secant a b) :
    P.endpoint a b b-P.endpoint a b a = answer c a b := by
  rw [Cubic.difference hab hb hp hk,rescale_radius h hp,rescale_radius h hp,
    rescale_long h hp,rescale_long h hp,rescale_short h hp,rescale_short h hp,
    mul_div_mul_left _ _ hp.ne',mul_div_mul_left _ _ (pow_ne_zero _ hp.ne'),h.1,answer]
  field_simp
  ring

/-- The original integral is determined by q and the locations of
the two wells. -/
theorem normalized (hq : 3 ≤ q) (h : Wells q s θ φ) :
    instantonAction q s θ φ = answer (shape q) (weight θ) (weight φ) :=
  (action_formula hq h).trans (rescale_result (locations h).2.2 (locations h).2.1.2
    (ratios hq s) (leading hq h.1) (secant_pos hq h))

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
