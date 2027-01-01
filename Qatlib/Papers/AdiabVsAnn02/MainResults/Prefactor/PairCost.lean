/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.LogCost
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adding the two regularized corrections
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

variable {u v a b c d p m L : ℝ} {n : ℕ}

/-- The derivative of the joint correction. -/
def shield (d a b u : ℝ) := bump d (u-a)+bump d (u-b)

/-- Its elementary primitive. -/
def weightCost (d a b u : ℝ) := logWeight d a u+logWeight d b u

/-- Each factor is bounded in height by the same scale. -/
theorem shield_bounds (hd : 0 < d) (a b u : ℝ) :
    0 < shield d a b u ∧ shield d a b u ≤ 2*d := by
  have h₁ := bump_bounds hd (u-a)
  have h₂ := bump_bounds hd (u-b)
  exact ⟨add_pos h₁.1 h₂.1,(add_le_add h₁.2.1 h₂.2.1).trans_eq (two_mul _).symm⟩

/-- A common positive contribution remains near either well. -/
theorem shield_lower (hd : 0 < d) (a b u : ℝ) :
    d^2 ≤ shield d a b u*(d+nearest a b u) := by
  have h₁ := bump_bounds hd (u-a)
  have h₂ := bump_bounds hd (u-b)
  unfold nearest shield
  rcases le_total |u-a| |u-b| with h|h
  · rw [min_eq_left h]
    exact h₁.2.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right h₂.1.le) (by positivity))
  rw [min_eq_right h]
  exact h₂.2.2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left h₁.1.le) (by positivity))

/-- A uniform two-Lipschitz bound for the joint correction. -/
theorem shield_lip (hd : 0 < d) (a b u v : ℝ) :
    |shield d a b u-shield d a b v| ≤ 2*|u-v| := by
  unfold shield
  rw [add_sub_add_comm,two_mul]
  have h₁ := bump_lip hd (u-a) (v-a)
  have h₂ := bump_lip hd (u-b) (v-b)
  rw [sub_sub_sub_cancel_right] at h₁ h₂
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- The correction incurs only a logarithmic loss in lattice units. -/
theorem weightCost_bound (hn : 3 ≤ n) (hd : 1/(n:ℝ) ≤ d)
    (hu : |u-a| ≤ 1) (hv : |u-b| ≤ 1) :
    |weightCost d a b u| ≤ d^2*(4*log n) := by
  have he := (abs_add_le _ _).trans (add_le_add
    (logWeight_bound hn hd hu) (logWeight_bound hn hd hv))
  unfold weightCost
  linarith only [he]

/-- The exact derivative of the correction. -/
theorem weightCost_deriv (hd : 0 < d) (a b u : ℝ) :
    HasDerivAt (weightCost d a b) (shield d a b u) u :=
  (logWeight_deriv hd a u).add (logWeight_deriv hd b u)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
