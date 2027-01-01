/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Correction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quantitative small-root-mass estimate for every low-energy vector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- The balanced shift contributes only a bounded error per layer. -/
theorem balanced_bound (x y : ℝ) :
    F.balancedError x y ≤ budget d*(x^2+y^2) := by
  have h₁ : |F.b + F.tailX| ≤ d+6 := by
    have hh := abs_add_le F.b F.tailX
    rw [abs_of_nonneg F.b_range.1] at hh
    linarith only [hh,F.b_range.2,F.tailX_bound]
  have h₂ : (F.b+F.tailX)*x*y ≤ (d+6)*(x^2+y^2) := by
    have hu : |x*y| ≤ x^2+y^2 := abs_le.mpr
      ⟨by nlinarith only [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y],
       by nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]⟩
    rw [mul_assoc]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul h₁ hu (abs_nonneg _) (by linarith only [F.strong])
  have h₃ : (F.L+F.R+F.f)/2+F.R/2-F.tailY ≤ 3*d+2 := by
    linarith only [F.L_le,F.R_upper,F.f_range.2,(abs_le.mp F.tailY_bound).1]
  have h₄ : F.L/2+(d+6) ≤ budget d := by
    linarith only [F.L_le,budget_lower F.strong,F.strong]
  have h₅ : (3*d+2)+(d+6) ≤ budget d := by linarith only [budget_lower F.strong]
  unfold balancedError residue layerPart correction
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg y),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg x),mul_le_mul_of_nonneg_right h₅ (sq_nonneg y)]

/-- Any unit-scale low energy suppresses the total root-excited mass
when n times the remaining transverse field is large. -/
theorem low {x y : ℕ → ℝ} (he : F.energy n x y ≤ normSq n x y) :
    (n:ℝ)*(1-s)*mass n y ≤ 4*budget d^2*normSq n x y := by
  have h₁ : ∑ j ∈ range (n+1), F.balancedError (x j) (y j) ≤ budget d*normSq n x y := by
    rw [normSq,mass,mass,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun j _ => F.balanced_bound _ _
  have h₂ := add_nonneg (mass_nonneg n x) (mass_nonneg n y)
  have h₃ : 1 ≤ budget d := by linarith only [budget_base F.strong]
  have h₄ : F.energy n x y ≤ budget d*normSq n x y :=
    he.trans (le_mul_of_one_le_left h₂ h₃)
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add h₄ h₁) (budget_pos F.strong).le
  linarith only [h₅,F.root_mass n x y]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
