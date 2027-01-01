/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Cubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the two chords from contact values and slopes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

namespace Cubic

variable {P : Cubic} {a b x : ℝ}

private theorem first (h : P.Contact x) (hz : pair a b x = 0) :
    (2*P.secant a b*P.offset a b-1+(P.secant a b^2+1)*(a+b))*x+
      (P.offset a b^2-(P.secant a b^2+1)*(a*b)) = 0 := by
  have he := h.1
  rw [P.divide a b x,hz,zero_mul,zero_add] at he
  unfold chord arc at he
  unfold pair at hz
  linear_combination he - (P.secant a b^2+1)*hz

/-- Comparing the constant and linear terms of the squared chord with
the semicircle equation determines two relations between its coefficients. -/
theorem identities (hab : a < b) (ha : P.Contact a) (hb : P.Contact b) :
    2*P.secant a b*P.offset a b-1+(P.secant a b^2+1)*(a+b) = 0 ∧
      P.offset a b^2-(P.secant a b^2+1)*(a*b) = 0 :=
  linear_zero hab (first ha (by simp [pair])) (first hb (by simp [pair]))

/-- The squared chord has a known quadratic remainder. -/
theorem remainder (hab : a < b) (ha : P.Contact a) (hb : P.Contact b) (x : ℝ) :
    P.chord a b x^2-arc x = (P.secant a b^2+1)*pair a b x := by
  obtain ⟨hs,hp⟩ := identities hab ha hb
  unfold chord arc pair
  linear_combination x*hs + hp

private theorem quotient (hab : a < b) (ha : P.Contact a) (hb : P.Contact b)
    (hx : P.Contact x) (hz : pair a b x = 0) (hn : 2*x-(a+b) ≠ 0) :
    2*(P.A*P.offset a b+P.bend a b*P.secant a b+P.A*P.secant a b*(a+b))*x+
      (2*P.bend a b*P.offset a b+(P.secant a b^2+1)-2*P.A*P.secant a b*(a*b)) = 0 := by
  have ht := hx.2
  rw [P.divide a b x,P.divide_slope a b x,hz,zero_mul,zero_add,zero_mul,add_zero] at ht
  have he : 2*P.axis a b x*P.chord a b x+(P.secant a b^2+1) = 0 := by
    apply (mul_eq_zero.mp (show (2*x-(a+b))*
      (2*P.axis a b x*P.chord a b x+(P.secant a b^2+1)) = 0 from ?_)).resolve_left hn
    unfold chord at *
    linear_combination ht - (identities hab ha hb).1
  unfold axis chord at he
  unfold pair at hz
  linear_combination he - 2*P.A*P.secant a b*hz

/-- Two further identities, this time from tangency at both ends. -/
theorem tangency (hab : a < b) (ha : P.Contact a) (hb : P.Contact b) :
    2*(P.A*P.offset a b+P.bend a b*P.secant a b+P.A*P.secant a b*(a+b)) = 0 ∧
      2*P.bend a b*P.offset a b+(P.secant a b^2+1)-2*P.A*P.secant a b*(a*b) = 0 :=
  linear_zero hab (quotient hab ha hb ha (by simp [pair]) (by linarith only [hab]))
    (quotient hab ha hb hb (by simp [pair]) (by linarith only [hab]))

end Cubic

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
