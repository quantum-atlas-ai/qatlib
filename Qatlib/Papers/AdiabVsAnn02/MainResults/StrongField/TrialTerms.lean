/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TrialEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise bounds for the complete trial squares including the diagonal remainder
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- The combined local masses count each shifted first-moment term at most twice. -/
theorem local_total (n : ℕ) (y : ℕ → ℝ) :
    (∑ j ∈ range (n+1), localMass y j) ≤ 2*moment₁ (n+1) y := by
  have h₁ : (∑ j ∈ range (n+1), ((j:ℝ)+1)*(y j)^2) ≤ moment₁ (n+1) y :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
  have h₂ : (∑ j ∈ range (n+1), ((j:ℝ)+1)*(y (j+1))^2) ≤ moment₁ (n+1) y := by
    rw [moment₁,sum_range_succ' _ (n+1)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    refine sum_le_sum fun j _ => ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  simp only [localMass,mul_add,sum_add_distrib]
  linarith only [h₁,h₂]

namespace Frame
variable (F : Frame d s)

/-- Coefficient used for both directions in the trial estimate. -/
def termCost (d : ℝ) := budget d*(2*budget d^3)+budget d

private theorem combine_trial {a u v M : ℝ} (ha : a ≤ budget d)
    (hu : u^2 ≤ 2*budget d^3*M) (hv : v^2 ≤ M) :
    a*u^2+F.N/2*v^2 ≤ termCost d*M := by
  have hp := budget_pos F.strong
  have h₁ := mul_le_mul ha hu (sq_nonneg _) hp.le
  have h₂ := mul_le_mul (show F.N/2 ≤ budget d by linarith only [F.N_upper,hp])
    hv (sq_nonneg _) hp.le
  unfold termCost
  linarith only [h₁,h₂]

/-- One downward summand for the test vector. -/
theorem lower_trial (hn : 0 < n) (hj : j ≤ n) :
    lowerAt n F.down F.trialX (F.trialY n) j ≤ termCost d*localMass (F.trialY n) j := by
  rw [F.lowerAt_eq]
  refine F.combine_trial ?_ (F.fall_trial_sq hn hj) ?_
  · have ht : F.t ≤ 1 := by linarith only [F.sum_weights,F.u_nonneg]
    linarith only [mul_le_of_le_one_right F.L_pos.le ht,F.L_le,budget_base F.strong]
  · rw [mul_pow,level_sq,Nat.cast_add,Nat.cast_one,localMass]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- One upward summand, including the last exterior term. -/
theorem upper_trial (hn : 0 < n) (hj : j ≤ n) :
    raiseAt n F.up F.trialX (F.trialY n) (j+1) ≤ termCost d*localMass (F.trialY n) j := by
  rw [F.raiseAt_eq]
  refine F.combine_trial ?_ (F.rise_trial_sq hn hj) ?_
  · have ht : F.t ≤ 1 := by linarith only [F.sum_weights,F.u_nonneg]
    linarith only [mul_le_of_le_one_right F.R_pos.le ht,F.R_upper,budget_lower F.strong,F.strong]
  · rw [Nat.add_sub_cancel,mul_pow,level_sq,Nat.cast_add,Nat.cast_one,localMass]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

/-- The first exterior upward term vanishes for the test vector. -/
theorem upper_zero (n : ℕ) : raiseAt n F.up F.trialX (F.trialY n) 0 = 0 := by
  simp [raiseAt,up,F.root_start,level]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
