/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Inversion of a logarithmic resource budget

For [AmyEtAl2017], Eq. (2), rescale the real bit budget to put the equality
in product-log form. Prove equivalence and uniqueness on the positive
branch. Zero overhead has a separate linear solution. The scalar model
uses supplied resource parameters and does not implement a hash or search.

[Fixed preprint](https://arxiv.org/abs/1603.09383v3)
-/

set_option autoImplicit false

namespace Qatlib.Papers.QPreimage16.BudgetInversion

/-- The logarithmic model for the scalar resource exponent. -/
noncomputable def logBudget (v k : ℝ) : ℝ :=
  k / 2 + v * (Real.log k / Real.log 2)

/-- The product-log argument in the model's change of variable. -/
noncomputable def scaledBits (v k : ℝ) : ℝ := (Real.log 2 / v) * k / 2

/-- Rewrite the resource equality as the positive product-log equation. -/
theorem budget_eq_iff_product_log {v k : ℝ} (hv : 0 < v) (hk : 0 < k) (C : ℝ) :
    logBudget v k = C ↔
      scaledBits v k * Real.exp (scaledBits v k) =
        (Real.log 2 / v / 2) * Real.exp (Real.log 2 / v * C) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a := Real.log 2 / v with ha
  have haPos : 0 < a := div_pos hlog hv
  have harg : a * logBudget v k = scaledBits v k + Real.log k := by
    rw [ha]
    unfold logBudget scaledBits
    field_simp [hv.ne', hlog.ne']
  have hex : scaledBits v k * Real.exp (scaledBits v k) =
      (a / 2) * Real.exp (a * logBudget v k) := by
    rw [harg, Real.exp_add, Real.exp_log hk, scaledBits, ← ha]
    ring
  rw [hex]
  simp only [mul_right_inj' (half_pos haPos).ne', Real.exp_injective.eq_iff,
    mul_right_inj' haPos.ne']

/-- The resource model is strictly increasing on its positive domain for nonnegative overhead. -/
theorem strict_mono_log_budget {v : ℝ} (hv : 0 ≤ v) :
    StrictMonoOn (logBudget v) (Set.Ioi (0 : ℝ)) := by
  intro k hk l _ hl
  have hlog := Real.log_lt_log (show 0 < k from hk) hl
  have hden : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale := mul_le_mul_of_nonneg_left ((div_lt_div_iff_of_pos_right hden).2 hlog).le hv
  unfold logBudget
  linarith

/-- Zero overhead leaves precisely the linear budget equation. -/
theorem zero_overhead_eq (k C : ℝ) : logBudget 0 k = C ↔ k = 2 * C := by
  unfold logBudget
  constructor <;> intro h <;> linarith

end Qatlib.Papers.QPreimage16.BudgetInversion
