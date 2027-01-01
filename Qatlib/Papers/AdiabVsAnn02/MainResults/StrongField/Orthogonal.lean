/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.SumSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform separation on the orthogonal hyperplane in excitation coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Multiplier in the norm estimate on the selected hyperplane. -/
def factor (d : ℝ) := 1+8*budget d^3+12*budget d^4

/-- The factor is at least one. -/
theorem factor_one (hd : 1 < d) : 1 ≤ factor d := by
  have hp := budget_pos hd
  unfold factor
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- The squared recurrence bounds both components in terms of the
nonnegative shifted squares and the excited-root mass. -/
theorem perpendicular_mass (n : ℕ) {x : ℕ → ℝ} (hx : x 0 = 0) (y : ℕ → ℝ) :
    normSq n x y ≤ factor d*(F.price n x y + mass n y) := by
  have hp := budget_pos F.strong
  have h₀ := F.price_nonneg n x y
  have h₁ := mul_le_mul_of_nonneg_left (F.summed n hx y) hp.le
  have h₂ := mul_le_mul_of_nonneg_right F.contraction (mass_nonneg n x)
  have h₃ := mass_nonneg n y
  have h₄ := mul_nonneg (show 0 ≤ 1+12*budget d^4 by positivity) h₀
  have h₅ := mul_nonneg (show 0 ≤ 8*budget d^3 by positivity) h₃
  unfold normSq factor
  linarith only [h₁,h₂,h₄,h₅]

/-- Common scale for the upper and lower energy tests. -/
def scale (d : ℝ) := 16*factor d

/-- The scale is positive for every multiplier under consideration. -/
theorem scale_le (hd : 1 < d) : 16 ≤ scale d := by
  unfold scale
  linarith only [factor_one hd]

/-- Finite threshold on the total remaining transverse field. -/
def threshold (d : ℝ) := 4*budget d^2*(2*factor d+errorScale d (scale d))

private theorem absorbed {x y : ℕ → ℝ} (he : F.energy n x y ≤ normSq n x y)
    (hn : threshold d ≤ (n:ℝ)*(1-s)) :
    2*factor d*mass n y ≤ normSq n x y := by
  have hp := budget_pos F.strong
  have hs := (show (0:ℝ) ≤ 16 by norm_num).trans (scale_le F.strong)
  have h₁ : 4*budget d^2*(2*factor d) ≤ (n:ℝ)*(1-s) := by
    apply le_trans _ hn
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (errorScale_nonneg F.strong hs)) (by positivity)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (mass_nonneg n y)).trans (F.low he)
  apply le_of_mul_le_mul_left _ (show 0 < 4*budget d^2 by positivity)
  rw [← mul_assoc]
  exact h₂

/-- Strict lower barrier, measured from the common shifted reference,
for every vector whose unexcited coordinate vanishes. -/
theorem barrier (hn : threshold d ≤ (n:ℝ)*(1-s)) {x : ℕ → ℝ} (hx : x 0 = 0) (y : ℕ → ℝ) :
    6*normSq n x y ≤ scale d*F.shifted n x y := by
  have h₀ : 0 ≤ normSq n x y := add_nonneg (mass_nonneg n x) (mass_nonneg n y)
  have hs := scale_le F.strong
  have hp : 0 ≤ scale d := by linarith only [hs]
  by_cases he : F.energy n x y ≤ normSq n x y
  · have hb := F.perpendicular_mass n hx y
    have h₁ := F.absorbed he hn
    have h₂ : 4*budget d^2*errorScale d (scale d) ≤ (n:ℝ)*(1-s) := by
      apply le_trans _ hn
      have hu : 0 ≤ 2*factor d := by linarith only [factor_one F.strong]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu) (by positivity)
    have h₃ := (abs_le.mp (F.transfer_low hp he h₂)).2
    unfold scale at h₃ ⊢
    linarith only [hb,h₁,h₃]
  · have h₁ : normSq n x y ≤ F.shifted n x y :=
      (le_of_not_ge he).trans (le_add_of_nonneg_right (mul_nonneg F.offset.1 h₀))
    exact mul_le_mul (by linarith only [hs]) h₁ h₀ hp

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
