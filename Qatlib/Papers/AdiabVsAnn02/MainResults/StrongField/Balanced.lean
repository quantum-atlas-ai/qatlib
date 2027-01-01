/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Balanced shift estimate controlling total root-excited mass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Equal shares of the full quadratic form give a uniform lower
estimate even in the high-excitation part of each chain. -/
def halfGram (U V W : ℝ) := F.gram U V W/2

/-- Correction in the balanced estimate. -/
def balancedError := F.residue (F.L/2) (F.R/2) ((F.L+F.R+F.f)/2) (F.b/2)

/-- The full quadratic form split evenly between both shifts. -/
theorem balanced (n : ℕ) (x y : ℕ → ℝ) :
    lowerSum n F.halfGram x y + raiseSum n F.halfGram x y =
      F.energy n x y + ∑ j ∈ range (n+1), F.balancedError (x j) (y j) := by
  have h : F.halfGram = triple (F.L/2) (F.R/2) ((F.L+F.R+F.f)/2) (F.b/2) F.k (F.e/2) := by
    funext U V W
    unfold halfGram gram triple
    ring
  have hh (r : ℝ) : r-r/2 = r/2 := by ring
  rw [h]
  simpa only [hh,balancedError] using
    F.merge n x y (F.L/2) (F.R/2) ((F.L+F.R+F.f)/2) (F.b/2) (F.e/2)

private theorem lower_bound (U V W : ℝ) :
    (1-s)*(V^2+W^2) ≤ 2*budget d*F.halfGram U V W := by
  have h₀ := mul_nonneg F.c_pos.le (show 0 ≤ V^2+W^2 by positivity)
  have h₁ := F.coercive U V W
  have h₂ : 0 < 4*d+1 := by linarith only [F.strong]
  have h₃ : 0 ≤ F.gram U V W :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (mul_nonneg F.excess.le F.c_pos.le)
      (by positivity)).trans h₁) h₂
  apply le_of_mul_le_mul_left _ F.excess
  unfold halfGram
  linarith only [h₁,mul_le_mul_of_nonneg_right (budget_schur F.strong) h₃]

/-- The factor n(1−s) multiplies the entire excited-root norm.
This bound uses no orthogonality constraint on the vector. -/
theorem root_mass (n : ℕ) (x y : ℕ → ℝ) :
    (n:ℝ)*(1-s)*mass n y ≤
      2*budget d*(F.energy n x y + ∑ j ∈ range (n+1), F.balancedError (x j) (y j)) := by
  rw [← F.balanced,mul_add]
  refine le_add_of_le_of_nonneg ?_ ?_
  · rw [mul_comm (n:ℝ),mul_assoc,← lower_mass,lowerSum,mul_sum,mul_sum]
    exact sum_le_sum fun _ _ => F.lower_bound _ _ _
  · rw [raiseSum,mul_sum]
    apply sum_nonneg
    intro j _
    unfold raiseAt
    exact (mul_nonneg F.c_pos.le (by positivity)).trans (F.lower_bound _ _ _)

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
