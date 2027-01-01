/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Squares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single size-independent bound for shifted coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Auxiliary coefficient bound chosen only from the fixed multiplier.
The explicit constants leave room for the transverse estimate and for
the separation of the shifted leaf coefficients. -/
def budget (d : ℝ) := 4096 + 4*d + 64*((4*d+1)*(2*d)/(d^2-1))

/-- Lower bound on the common estimate. -/
theorem budget_lower (hd : 1 < d) : 4096+4*d ≤ budget d := by
  have hp : 0 < d := zero_lt_one.trans hd
  have he : 0 < d^2-1 := by nlinarith only [hd]
  unfold budget
  exact le_add_of_nonneg_right (by positivity)

/-- The estimate is larger than all fixed numerical coefficients. -/
theorem budget_base (hd : 1 < d) : 4096 ≤ budget d := by
  linarith only [budget_lower hd,hd]

/-- Positivity of the common estimate. -/
theorem budget_pos (hd : 1 < d) : 0 < budget d := by linarith only [budget_base hd]

/-- The estimate bounds the inverse normalized Schur coercivity. -/
theorem budget_schur (hd : 1 < d) : 4*d+1 ≤ budget d*(d^2-1) := by
  have h₀ : 0 < d^2-1 := by nlinarith only [hd]
  have h₁ : 0 < d := zero_lt_one.trans hd
  unfold budget
  rw [add_mul,mul_assoc 64,div_mul_cancel₀ _ h₀.ne']
  nlinarith only [mul_nonneg (show 0 ≤ 4096+4*d by positivity) h₀.le,hd]

/-- The loss in the recurrence is bounded below independently of
the path point. -/
theorem budget_m : 64 ≤ budget d*F.m := by
  have hp := zero_lt_one.trans F.strong
  have h₀ : 1 ≤ (4*d+1)*(2*d)/(d^2-1)*F.m := by
    rw [div_mul_eq_mul_div]
    exact (one_le_div F.excess).mpr F.m_lower
  unfold budget
  linarith only [h₀,mul_nonneg (show 0 ≤ 4096+4*d by positivity) F.m_pos.le]

/-- Size-independent contraction estimate without dividing by rho. -/
theorem contraction : 1 ≤ budget d*(1-F.ρ) := by
  have h₀ := budget_pos F.strong
  linarith only [mul_le_mul_of_nonneg_left F.ρ_bound h₀.le,F.budget_m]

/-- The root scaling dominates the initial transverse scale. -/
theorem R_lower : 1-s ≤ F.R :=
  le_mul_of_one_le_right F.c_pos.le (F.strong.le.trans F.d_le)

/-- Uniform upper bound on the unnormalized root coefficient. -/
theorem R_upper : F.R ≤ 2*d :=
  (mul_le_of_le_one_left F.S_pos.le (by linarith only [F.time.1] : 1-s ≤ 1)).trans F.S_le

/-- The last diagonal remainder is bounded by the original diagonal. -/
theorem N_upper : F.N ≤ budget d := by
  have h₀ : F.f ≤ 1 := by
    have h₁ := mul_le_of_le_one_right F.time.1 F.p_lt.le
    exact (mul_le_of_le_one_right (mul_nonneg F.time.1 F.P_nonneg)
      (F.ordered.trans F.p_lt.le)).trans (h₁.trans F.time.2.le)
  unfold N
  have h₁ := mul_nonneg (mul_nonneg F.L_pos.le F.t_pos.le) (sq_nonneg F.α)
  have h₂ := mul_nonneg (mul_nonneg F.L_pos.le F.u_nonneg) (sq_nonneg F.β)
  linarith only [h₁,h₂,F.L_le,F.R_upper,h₀,budget_lower F.strong,F.strong]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
