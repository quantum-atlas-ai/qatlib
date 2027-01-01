/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Quartic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict order of the quartic after division by the squared argument
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

variable {e x y d l r : ℝ}

/-- Comparing the quartic at two positive arguments after clearing
their square denominators is strictly order preserving. -/
theorem ordered_equation (he : e ∈ Set.Ioo (0:ℝ) 1) (hx : 0 < x) (hxy : x < y) :
    y^2*equation e x < x^2*equation e y := by
  have hy := hx.trans hxy
  have h₁ : 0 < 8-8*e := by linarith only [he.2]
  have h₂ : 0 < 20*e-2*e^2 := by nlinarith only [he.1,he.2]
  have h₃ : 0 < 4*e-e^2 := by nlinarith only [he.1,he.2]
  rw [← sub_pos]
  have heq : x^2*equation e y-y^2*equation e x =
      (y-x)*(6*x^2*y^2*(x+y)+(8-8*e)*x^2*y^2+(20*e-2*e^2)*x*y+
        (4*e-e^2)*(x+y)) := by unfold equation; ring
  rw [heq]
  exact mul_pos (sub_pos.mpr hxy) (by positivity)

/-- The quartic has at most one positive zero. -/
theorem equation_unique (he : e ∈ Set.Ioo (0:ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (h₁ : equation e x = 0) (h₂ : equation e y = 0) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have he' := ordered_equation he hx h
    rw [h₁,h₂,mul_zero,mul_zero] at he'
    exact (lt_irrefl _ he').elim
  · exact h
  · have he' := ordered_equation he hy h
    rw [h₁,h₂,mul_zero,mul_zero] at he'
    exact (lt_irrefl _ he').elim

/-- Two directed evaluations bracket any positive root. -/
theorem equation_bracket (he : e ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d)
    (h : equation e d = 0) (h₁ : equation e l < 0)
    (h₂ : 0 < equation e r) (hr : 0 < r) : d ∈ Set.Ioo l r := by
  constructor
  · rcases lt_trichotomy l d with ht|ht|ht
    · exact ht
    · exact ((ht ▸ h₁ : equation e d < 0).ne h).elim
    have hm := ordered_equation he hd ht
    rw [h,mul_zero] at hm
    exact ((mul_neg_of_pos_of_neg (pow_pos hd 2) h₁).not_ge hm.le).elim
  · rcases lt_trichotomy d r with ht|ht|ht
    · exact ht
    · exact (h₂.ne' (ht ▸ h)).elim
    have hm := ordered_equation he hr ht
    rw [h,mul_zero] at hm
    exact ((mul_pos (pow_pos hd 2) h₂).not_ge hm.le).elim

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
