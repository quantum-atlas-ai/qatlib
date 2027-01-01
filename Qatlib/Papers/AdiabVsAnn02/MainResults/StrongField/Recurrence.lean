/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-step recurrence with an error measured by the shifted squares
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- A ladder coefficient is nonnegative. -/
theorem level_nonneg (j : ℕ) : 0 ≤ level j := sqrt_nonneg _

/-- Ladder coefficients are ordered by the excitation count. -/
theorem level_mono {i j : ℕ} (h : i ≤ j) : level i ≤ level j :=
  sqrt_le_sqrt (by exact_mod_cast h)

/-- The first nontrivial excitation coefficient is at least one. -/
theorem level_succ (j : ℕ) : 1 ≤ level (j+1) := by
  have h : level 1 = 1 := by simp [level]
  exact h.symm.trans_le (level_mono (by omega))

namespace Frame
variable (F : Frame d s)

private theorem triangle (a b c : ℝ) : |a| ≤ |a+b+c|+|b|+|c| := by
  have h := abs_sub (a+b+c) (b+c)
  rw [show a+b+c-(b+c)=a by ring] at h
  linarith only [h,abs_add_le b c]

private theorem fall_abs (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    level (j+1)*|x (j+1)| ≤ |F.fall n x y j| +
      level (j+1)*(budget d*|y (j+1)|) + F.δ*(level (n-j)*|y j|) := by
  have h := triangle (level (j+1)*x (j+1)) (F.α*(level (j+1)*y (j+1)))
    (F.δ*(level (n-j)*y j))
  rw [abs_mul,abs_of_nonneg (level_nonneg _),abs_mul F.α,abs_mul F.δ,
    abs_of_nonneg F.δ_nonneg,abs_mul (level (j+1)) (y _),
    abs_of_nonneg (level_nonneg _),abs_mul (level (n-j)),abs_of_nonneg (level_nonneg _)] at h
  have hu := mul_le_mul_of_nonneg_right F.α_upper
    (mul_nonneg (level_nonneg (j+1)) (abs_nonneg (y (j+1))))
  unfold fall
  linarith only [h,hu]

private theorem rise_abs (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    F.δ*(level (n-j)*|y j|) ≤ |F.δ*F.rise n x y j| +
      level (j+1)*(F.ρ*|x (j-1)| + budget d*|y (j-1)|) := by
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (level_mono (show n-j ≤ n+1-j by omega)) (abs_nonneg (y j))) F.δ_nonneg
  have h := triangle (F.δ*(level (n+1-j)*y j))
    (F.ρ*(level j*x (j-1))) (F.ρ*F.β*(level j*y (j-1)))
  have he : F.δ*(level (n+1-j)*y j)+F.ρ*(level j*x (j-1))+F.ρ*F.β*(level j*y (j-1)) =
      F.δ*F.rise n x y j := by unfold rise; rw [← F.ratio]; ring
  rw [he,abs_mul F.δ,abs_of_nonneg F.δ_nonneg,abs_mul (level (n+1-j)),
    abs_of_nonneg (level_nonneg _),abs_mul F.ρ,abs_of_nonneg F.ρ_nonneg,
    abs_mul (level j) (x _),abs_of_nonneg (level_nonneg _),abs_mul (F.ρ*F.β),
    abs_mul F.ρ,abs_of_nonneg F.ρ_nonneg,abs_mul (level j) (y _),
    abs_of_nonneg (level_nonneg _)] at h
  have hb := (mul_le_of_le_one_left (abs_nonneg F.β) F.ρ_le).trans F.β_upper
  have hu := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (level_nonneg j) (abs_nonneg (y (j-1))))
  have hm := mul_le_mul_of_nonneg_right (level_mono (Nat.le_succ j)) (add_nonneg
    (mul_nonneg F.ρ_nonneg (abs_nonneg (x (j-1))))
    (mul_nonneg (budget_pos F.strong).le (abs_nonneg (y (j-1)))))
  linarith only [hv,h,hu,hm]

/-- In the low sector, each ordinary-bit amplitude follows a
strictly contracting two-step recurrence up to controlled terms. -/
theorem recurrence (n : ℕ) (x y : ℕ → ℝ) (j : ℕ) :
    |x (j+1)| ≤ F.ρ*|x (j-1)| +
      (|F.fall n x y j| + |F.δ*F.rise n x y j| +
       budget d*|y (j+1)| + budget d*|y (j-1)|) := by
  have h₁ := F.fall_abs n x y j
  have h₂ := F.rise_abs n x y j
  have h₃ := le_mul_of_one_le_left (abs_nonneg (F.fall n x y j)) (level_succ j)
  have h₄ := le_mul_of_one_le_left (abs_nonneg (F.δ*F.rise n x y j)) (level_succ j)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (level_succ j))
  linarith only [h₁,h₂,h₃,h₄]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
