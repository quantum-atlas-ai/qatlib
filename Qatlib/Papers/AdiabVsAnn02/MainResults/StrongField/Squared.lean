/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Squared contraction inequality for successive excitation layers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

private theorem convex (a b : ℝ) : (F.ρ*a+b)^2 ≤ F.ρ*a^2 + budget d*b^2 := by
  have hp : 0 < 1-F.ρ := by linarith only [F.ρ_bound,F.m_pos]
  apply le_of_mul_le_mul_left _ hp
  have h₀ := mul_nonneg F.ρ_nonneg (sq_nonneg ((1-F.ρ)*a-b))
  have h₁ := mul_le_mul_of_nonneg_right F.contraction (sq_nonneg b)
  linarith only [h₀,h₁]

private theorem four (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-c-d)]

private theorem local_loss (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    (|F.fall n x y j| + |F.δ*F.rise n x y j| +
      budget d*|y (j+1)| + budget d*|y (j-1)|)^2 ≤
    4*(budget d*lowerAt n F.down x y j + 2*budget d*raiseAt n F.up x y j +
      budget d^2*((y (j+1))^2+(y (j-1))^2)) := by
  have h := four |F.fall n x y j| |F.δ*F.rise n x y j|
    (budget d*|y (j+1)|) (budget d*|y (j-1)|)
  simp only [sq_abs,mul_pow (budget d)] at h
  linarith only [h,F.fall_bound n x y j,F.rise_bound n x y j]

/-- Squared recurrence ready for summation, with both endpoint
indices interpreted by natural-number subtraction. -/
theorem squared_step (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    (x (j+1))^2 ≤ F.ρ*(x (j-1))^2 +
      4*budget d^2*lowerAt n F.down x y j + 8*budget d^2*raiseAt n F.up x y j +
      4*budget d^3*((y (j+1))^2+(y (j-1))^2) := by
  have h₁ := (pow_le_pow_left₀ (abs_nonneg _) (F.recurrence n x y j) 2).trans (F.convex _ _)
  rw [sq_abs,sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (F.local_loss n x y j) (budget_pos F.strong).le
  linarith only [h₁,h₂]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
