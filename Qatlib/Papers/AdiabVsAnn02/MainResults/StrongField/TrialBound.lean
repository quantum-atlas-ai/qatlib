/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TrialTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform upper bound below the orthogonal barrier for sufficiently large n
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- The trial square sum is controlled by a finite first moment. -/
theorem trial_price (hn : 0 < n) :
    F.price n F.trialX (F.trialY n) ≤ 4*termCost d*moment₁ (n+1) (F.trialY n) := by
  have hp := budget_pos F.strong
  have ht : 0 ≤ termCost d := by unfold termCost; positivity
  have h₁ : lowerSum n F.down F.trialX (F.trialY n) ≤
      ∑ j ∈ range (n+1), lowerAt n F.down F.trialX (F.trialY n) j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
      F.lowerAt_nonneg _ _ _ _
  have h₂ := sum_le_sum (s := range (n+1)) fun j hj =>
    F.lower_trial hn (Nat.le_of_lt_succ (mem_range.mp hj))
  have h₃ : raiseSum n F.up F.trialX (F.trialY n) ≤
      ∑ j ∈ range (n+1), termCost d*localMass (F.trialY n) j := by
    rw [raiseSum,sum_range_succ',F.upper_zero,add_zero]
    exact sum_le_sum fun j hj => F.upper_trial hn (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [← mul_sum] at h₂ h₃
  unfold price
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (local_total n (F.trialY n)) ht]

/-- Explicit size threshold for the upper energy test, depending
only on the fixed field multiplier. -/
def trialThreshold (d : ℝ) :=
  (4*termCost d*scale d + errorScale d (scale d))*rootBound d

/-- The weighted sum and the excited mass are simultaneously small
for the selected test vector. -/
theorem trial_small (hn : 0 < n) (hb : trialThreshold d ≤ (n:ℝ)) :
    scale d*F.price n F.trialX (F.trialY n) +
      errorScale d (scale d)*mass n (F.trialY n) ≤ 1 := by
  have hp := budget_pos F.strong
  have ht : 0 ≤ termCost d := by unfold termCost; positivity
  have hs : 0 ≤ scale d := by linarith only [scale_le F.strong]
  have h₁ := mul_le_mul_of_nonneg_left (F.trial_price hn)
    (show 0 ≤ (n:ℝ)*scale d by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (F.root_moment hn)
    (show 0 ≤ 4*termCost d*scale d by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (F.root_trial_mass hn) (errorScale_nonneg F.strong hs)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  unfold trialThreshold at hb
  linarith only [hb,h₁,h₂,h₃]

/-- The shifted trial energy is at most two units at the same
scale for which the orthogonal barrier is six units. -/
theorem trial_bound (hn : 0 < n) (hb : trialThreshold d ≤ (n:ℝ)) :
    scale d*F.shifted n F.trialX (F.trialY n) ≤ 2*normSq n F.trialX (F.trialY n) := by
  have hs : 0 ≤ scale d := by linarith only [scale_le F.strong]
  have h₁ := (abs_le.mp (F.transfer hs n F.trialX (F.trialY n))).1
  have h₂ : mass n F.trialX ≤ normSq n F.trialX (F.trialY n) :=
    le_add_of_nonneg_right (mass_nonneg n _)
  linarith only [h₁,h₂,F.trial_norm n,F.trial_small hn hb]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
