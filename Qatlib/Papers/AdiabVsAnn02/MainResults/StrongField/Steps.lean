/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Leading combinations in the weighted squares
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Leading amplitude in the downward shifted square. -/
def fall (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :=
  level (j+1)*x (j+1)+F.α*(level (j+1)*y (j+1))+F.δ*(level (n-j)*y j)

/-- Leading amplitude in the upward shifted square. -/
def rise (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :=
  level (n+1-j)*y j+F.ε*(level j*x (j-1)+F.β*(level j*y (j-1)))

/-- Expansion of one downward term including the remainder. -/
theorem lowerAt_eq (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    lowerAt n F.down x y j =
      F.L*F.t*(F.fall n x y j)^2+F.N/2*(level (j+1)*y (j+1))^2 := rfl

/-- Expansion of one upward term including the remainder. -/
theorem raiseAt_eq (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    raiseAt n F.up x y j =
      F.R*F.t*(F.rise n x y j)^2+F.N/2*(level j*y (j-1))^2 := rfl

/-- Nonnegativity of one downward term. -/
theorem lowerAt_nonneg (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) : 0 ≤ lowerAt n F.down x y j :=
  (mul_nonneg (mul_pos F.L_pos F.t_pos).le (sq_nonneg _)).trans (F.down_le _ _ _)

/-- Nonnegativity of one upward term. -/
theorem raiseAt_nonneg (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) : 0 ≤ raiseAt n F.up x y j :=
  (mul_nonneg (mul_pos F.R_pos F.t_pos).le (sq_nonneg _)).trans (F.up_le _ _ _)

/-- The downward contribution controls the squared leading amplitude. -/
theorem fall_bound (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    (F.fall n x y j)^2 ≤ budget d*lowerAt n F.down x y j := by
  have h₁ := mul_le_mul F.L_lower F.t_lower (by norm_num) F.L_pos.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (F.fall n x y j))
  have h₃ := mul_le_mul_of_nonneg_right (budget_base F.strong) (F.lowerAt_nonneg n x y j)
  have h₄ : F.L*F.t*(F.fall n x y j)^2 ≤ lowerAt n F.down x y j := F.down_le _ _ _
  linarith only [h₂,h₃,h₄,F.lowerAt_nonneg n x y j]

/-- The upward amplitude is used with the transverse small factor. -/
theorem rise_bound (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    (F.δ*F.rise n x y j)^2 ≤ 2*budget d*raiseAt n F.up x y j := by
  have h₁ := mul_le_mul F.R_lower F.t_lower (by norm_num) F.R_pos.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (F.rise n x y j))
  have h₃ : F.R*F.t*(F.rise n x y j)^2 ≤ raiseAt n F.up x y j := F.up_le _ _ _
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans h₃) (budget_pos F.strong).le
  linarith only [h₄,mul_le_mul_of_nonneg_right F.δ_upper (sq_nonneg (F.rise n x y j))]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
