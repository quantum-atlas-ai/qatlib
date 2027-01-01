/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform bounds for the two shifted coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Range of the unmodified shift. -/
theorem shift_range : F.shift ∈ Set.Icc (0:ℝ) 5 := by
  have h₀ := mul_nonneg F.H_nonneg F.P_nonneg
  exact ⟨mul_nonneg h₀ F.h_pos.le,(mul_le_of_le_one_right h₀ F.h_le).trans
    ((mul_le_of_le_one_right F.H_nonneg F.p_lt.le).trans F.H_le)⟩

/-- The separation between shifts can be large near the critical
multiplier, but it does not grow with n. -/
theorem z_upper : |F.z| ≤ budget d/2 := by
  have h₀ := mul_pos F.m_pos F.h_pos
  have h₁ : 32 ≤ budget d*(F.m*F.h) := by
    have hp := mul_nonneg (budget_pos F.strong).le F.m_pos.le
    linarith only [F.budget_m,mul_le_mul_of_nonneg_left F.h_lower hp]
  have h₂ : F.H*F.P*F.h^2 = F.shift*F.h := by unfold shift; ring
  unfold z
  rw [abs_div,abs_of_pos h₀,div_le_iff₀ h₀,h₂]
  have h₃ := mul_nonneg F.shift_range.1 F.h_pos.le
  have h₄ := (mul_le_of_le_one_right F.shift_range.1 F.h_le).trans F.shift_range.2
  exact abs_le.mpr ⟨by linarith only [F.q_nonneg,h₁,h₄],by linarith only [F.Q_le,h₁,h₃]⟩

/-- Bound for the downward shift. -/
theorem α_upper : |F.α| ≤ budget d := by
  have hu : F.u ≤ 1 := by linarith only [F.t_pos,F.sum_weights]
  have h := abs_sub F.shift (F.u*F.z)
  rw [abs_mul,abs_of_nonneg F.u_nonneg,abs_of_nonneg F.shift_range.1] at h
  exact h.trans (by linarith only [mul_le_of_le_one_left (abs_nonneg F.z) hu,
    F.z_upper,F.shift_range.2,budget_base F.strong])

/-- Bound for the upward shift. -/
theorem β_upper : |F.β| ≤ budget d := by
  have ht : F.t ≤ 1 := by linarith only [F.u_nonneg,F.sum_weights]
  have h := abs_add_le F.shift (F.t*F.z)
  rw [abs_mul,abs_of_pos F.t_pos,abs_of_nonneg F.shift_range.1] at h
  exact h.trans (by linarith only [mul_le_of_le_one_left (abs_nonneg F.z) ht,
    F.z_upper,F.shift_range.2,budget_base F.strong])

/-- The coefficient used to transfer the upward square back to the
leaf recurrence absorbs the small transverse factor. -/
theorem δ_upper : F.δ^2 ≤ budget d*(1-s) := by
  have h₁ := pow_le_pow_left₀ F.δ_nonneg F.δ_le 2
  have h₂ := mul_nonneg F.time.1 F.c_pos.le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (budget_base F.strong) F.c_pos.le,
    F.c_pos]

/-- The squared coefficient in the upward branch stays bounded. -/
theorem ε_upper : F.ε^2 ≤ budget d := by
  linarith only [pow_le_pow_left₀ F.ε_nonneg F.ε_le 2,budget_base F.strong]

/-- The recurrence factor is no larger than one. -/
theorem ρ_le : F.ρ ≤ 1 := by linarith only [F.ρ_bound,F.m_pos]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
