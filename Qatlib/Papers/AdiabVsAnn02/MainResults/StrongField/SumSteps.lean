/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Squared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summation on the hyperplane with zero unexcited component
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- Norm of the first n positive layers, with zero layer retained
separately. -/
theorem next_mass (n : ℕ) (x : ℕ → ℝ) :
    (∑ j ∈ range n, x (j+1)^2) + (x 0)^2 = mass n x :=
  (sum_range_succ' (fun j => (x j)^2) n).symm

/-- The predecessor index can repeat the zero layer once. -/
theorem prev_mass (n : ℕ) (x : ℕ → ℝ) :
    (∑ j ∈ range n, x (j-1)^2) ≤ mass n x + (x 0)^2 := by
  have h₁ : ∑ j ∈ range n, x (j-1)^2 ≤ ∑ j ∈ range (n+1), x (j-1)^2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => sq_nonneg _
  rw [sum_range_succ'] at h₁
  simp only [Nat.add_sub_cancel,Nat.zero_sub] at h₁
  refine h₁.trans (add_le_add_left ?_ _)
  unfold mass
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => sq_nonneg _

namespace Frame
variable (F : Frame d s)

private theorem combined (n : ℕ) (x y : ℕ → ℝ) :
    4*budget d^2*lowerSum n F.down x y +
      8*budget d^2*(∑ j ∈ range n, raiseAt n F.up x y j) ≤
    8*budget d^2*F.price n x y := by
  have hu : (∑ j ∈ range n, raiseAt n F.up x y j) ≤ raiseSum n F.up x y :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
      F.raiseAt_nonneg n x y j
  have hl : 0 ≤ lowerSum n F.down x y := sum_nonneg fun j _ => F.lowerAt_nonneg n x y j
  unfold price
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (budget d)),
    mul_nonneg (sq_nonneg (budget d)) hl]

/-- Summed recurrence on the hyperplane perpendicular to the selected
product state. It uses no limiting normalization or spectral hypothesis. -/
theorem summed (n : ℕ) {x : ℕ → ℝ} (hx : x 0 = 0) (y : ℕ → ℝ) :
    mass n x ≤ F.ρ*mass n x + 8*budget d^2*F.price n x y + 12*budget d^3*mass n y := by
  have h₀ := budget_pos F.strong
  have hu := sum_le_sum (s := range n) fun j _ => F.squared_step n x y j
  simp only [sum_add_distrib,← mul_sum] at hu
  have h₁ := next_mass n x
  have h₂ := prev_mass n x
  rw [hx,zero_pow (by decide),add_zero] at h₁ h₂
  rw [h₁] at hu
  have h₃ : (∑ j ∈ range n, y (j+1)^2)+(∑ j ∈ range n, y (j-1)^2) ≤ 3*mass n y := by
    linarith only [next_mass n y,prev_mass n y,mass_nonneg n y]
  have hc := F.combined n x y
  unfold lowerSum at hc
  linarith only [hu,hc,mul_le_mul_of_nonneg_left h₂ F.ρ_nonneg,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ budget d^3 by positivity)]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
