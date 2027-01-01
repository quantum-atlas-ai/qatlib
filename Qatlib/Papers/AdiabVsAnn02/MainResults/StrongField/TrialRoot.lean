/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The root-excited component of the test vector is small in first moment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- Change of a transverse ladder factor over j steps. -/
theorem level_loss (hj : j ≤ n) : (level (n-j)-level n)^2 ≤ (j:ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_left (level_mono (Nat.sub_le n j)) (level_nonneg (n-j))
  have h₂ := level_sq (n-j)
  rw [Nat.cast_sub hj] at h₂
  linarith only [h₁,h₂,level_sq n]

namespace Frame
variable (F : Frame d s)

/-- The excited test component vanishes at the lowest layer. -/
theorem root_start (n : ℕ) : F.trialY n 0 = 0 := by simp [trialY,level]

private theorem root_sq (hn : 0 < n) (j : ℕ) :
    (n:ℝ)*(((j+1:ℕ):ℝ)+1)*(F.trialY n (j+1))^2 ≤
      2*budget d*(((j:ℝ)+1)^2*(F.trialX j)^2) := by
  have h₁ := congrArg (· ^ 2) (F.trial_root hn (j+1))
  rw [mul_pow,level_sq,neg_sq,mul_pow,mul_pow,level_sq,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one] at h₁
  have h₂ : ((j:ℝ)+1+1)*((j:ℝ)+1) ≤ 2*((j:ℝ)+1)^2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)]
  have h₃ := mul_le_mul F.ε_upper h₂ (by positivity) (budget_pos F.strong).le
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [congrArg (((j:ℝ)+1+1) * ·) h₁,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (F.trialX j))]

/-- Uniform numerator of the excited first-moment bound. -/
def rootBound (d : ℝ) := 2*budget d*momentBound d

/-- The extra endpoint term used in the upward branch is included. -/
theorem root_moment (hn : 0 < n) :
    (n:ℝ)*moment₁ (n+1) (F.trialY n) ≤ rootBound d := by
  have hp := budget_pos F.strong
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (F.second_bound n)
    (show 0 ≤ 2*budget d by positivity))
  rw [moment₁,sum_range_succ',F.root_start,zero_pow (by decide),mul_zero,add_zero,
    mul_sum,moment₂,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact F.root_sq hn j

/-- The actual excited mass is bounded by the same numerator. -/
theorem root_trial_mass (hn : 0 < n) :
    (n:ℝ)*mass n (F.trialY n) ≤ rootBound d := by
  have h : mass n (F.trialY n) ≤ mass (n+1) (F.trialY n) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => sq_nonneg _
  exact (mul_le_mul_of_nonneg_left (h.trans (mass_le_moment _ _))
    (by positivity)).trans (F.root_moment hn)

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
