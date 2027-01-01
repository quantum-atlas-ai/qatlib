/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Shifted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The local correction coefficients remain uniformly bounded
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- The extra root transition has absolute size at most d+1. -/
theorem tailX_bound : |F.tailX| ≤ d+1 := by
  have hd := zero_lt_one.trans F.strong
  have h₀ := mul_nonneg F.c_pos.le hd.le
  have h₁ := (mul_le_of_le_one_right h₀ (F.ordered.trans F.p_lt.le)).trans
    (mul_le_of_le_one_left hd.le (by linarith only [F.time.1]))
  have h₂ := (mul_le_of_le_one_right F.time.1 F.h_le).trans F.time.2.le
  unfold tailX
  rw [abs_of_nonneg (add_nonneg (mul_nonneg h₀ F.q_nonneg) (mul_nonneg F.time.1 F.h_pos.le))]
  exact add_le_add h₁ h₂

/-- The extra diagonal field has absolute size at most d+1. -/
theorem tailY_bound : |F.tailY| ≤ d+1 := by
  have hd := zero_lt_one.trans F.strong
  have h₀ := mul_nonneg F.c_pos.le hd.le
  have h₁ := (mul_le_of_le_one_right h₀ F.h_le).trans
    (mul_le_of_le_one_left hd.le (by linarith only [F.time.1]))
  have h₂ := (mul_le_of_le_one_right F.time.1 (F.ordered.trans F.p_lt.le)).trans F.time.2.le
  unfold tailY
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg h₀ F.h_pos.le),abs_of_nonneg (mul_nonneg F.time.1 F.q_nonneg)]
  exact add_le_add h₁ h₂

/-- Range of the mixed diagonal coefficient. -/
theorem f_range : F.f ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ := mul_nonneg F.time.1 F.P_nonneg
  have h₁ := mul_le_of_le_one_right F.time.1 F.p_lt.le
  exact ⟨mul_nonneg h₀ F.q_nonneg,(mul_le_of_le_one_right h₀
    (F.ordered.trans F.p_lt.le)).trans (h₁.trans F.time.2.le)⟩

/-- Root coefficient at a fixed level. -/
theorem b_range : F.b ∈ Set.Icc (0:ℝ) 5 :=
  ⟨mul_nonneg F.L_pos.le F.shift_range.1,
    (mul_le_of_le_one_left F.shift_range.1 F.L_le).trans F.shift_range.2⟩

/-- The energy subtracted by the two-shift calculation belongs to [0,1]. -/
theorem offset : F.L*F.u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg F.L_pos.le F.u_nonneg,(mul_le_of_le_one_right F.L_pos.le
    (by linarith only [F.sum_weights,F.t_pos])).trans F.L_le⟩

/-- The local mixed error coefficient is bounded independently of n. -/
theorem errorX_bound : |F.errorX| ≤ 3*budget d := by
  have h₁ := mul_le_of_le_one_left (abs_nonneg F.β) F.offset.2
  unfold errorX
  apply (abs_add_le _ _).trans
  rw [mul_assoc 2 F.L F.u,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) F.offset.1)]
  linarith only [h₁,F.β_upper,F.tailX_bound,budget_lower F.strong,F.strong]

/-- The local diagonal error coefficient is bounded independently of n. -/
theorem errorY_bound : |F.errorY| ≤ 4*budget d := by
  have h₀ : F.L*F.u*F.β^2 ≤ F.L+F.R+F.f := by
    have hh := F.N_pos
    unfold N at hh
    linarith only [hh,mul_nonneg (mul_pos F.L_pos F.t_pos).le (sq_nonneg F.α)]
  have h₁ := mul_le_of_le_one_right F.R_pos.le
    (show F.t ≤ 1 by linarith only [F.sum_weights,F.u_nonneg])
  unfold errorY
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg F.offset.1 (sq_nonneg F.β),F.N_pos,mul_pos F.R_pos F.t_pos,
      (abs_le.mp F.tailY_bound).2,F.offset.2,budget_lower F.strong,F.strong]
  · linarith only [h₀,h₁,F.N_upper,F.L_le,F.R_upper,F.f_range.2,
      (abs_le.mp F.tailY_bound).1,F.offset.1,budget_lower F.strong,F.strong]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
