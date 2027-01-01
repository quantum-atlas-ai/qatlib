/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite two-chain test vector adapted to the contraction ratio

The recurrence is defined at all natural indices. Only its first n+1
entries enter the physical vector. The extra value in the excited
chain is used to estimate the last upward square.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Ordinary-bit amplitudes of the test vector. Odd layers vanish. -/
def trialX : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | j+2 => F.ρ*level (j+1)*trialX j/level (j+2)

/-- Root-excited test amplitudes matched to the ordinary levels. -/
def trialY (n j : ℕ) := -(F.ε*(level j*F.trialX (j-1)))/level n

/-- The unexcited amplitude is fixed to one for every system size. -/
theorem trial_start : F.trialX 0 = 1 := rfl

/-- First ordinary excitation vanishes. -/
theorem trial_first : F.trialX 1 = 0 := rfl

/-- Exact cancellation in the limiting first square at each index. -/
theorem trial_rec (j : ℕ) :
    level (j+1)*F.trialX (j+1) = F.ρ*(level j*F.trialX (j-1)) := by
  cases j with
  | zero => simp [trial_first,level]
  | succ j =>
    rw [trialX,mul_div_cancel₀ _ (zero_lt_one.trans_le (level_succ (j+1))).ne',
      Nat.add_sub_cancel]
    ring

/-- Squared amplitudes are bounded by a geometric recurrence. -/
theorem trial_sq (j : ℕ) : (F.trialX (j+2))^2 ≤ F.ρ*(F.trialX j)^2 := by
  have h₁ := congrArg (· ^ 2) (F.trial_rec (j+1))
  rw [mul_pow,level_sq,mul_pow,mul_pow,level_sq,Nat.add_sub_cancel] at h₁
  have h₂ : F.ρ^2 ≤ F.ρ := by nlinarith only [F.ρ_nonneg,F.ρ_le]
  have h₃ := mul_le_mul h₂ (show ((j+1:ℕ):ℝ) ≤ (j+2:ℕ) by exact_mod_cast Nat.le_succ (j+1))
    (by positivity) F.ρ_nonneg
  apply le_of_mul_le_mul_left _ (show 0 < ((j+2:ℕ):ℝ) by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₃ (sq_nonneg (F.trialX j))]

/-- The second test component solves the scaled root equation exactly. -/
theorem trial_root (hn : 0 < n) (j : ℕ) :
    level n*F.trialY n j = -(F.ε*(level j*F.trialX (j-1))) := by
  exact mul_div_cancel₀ _ (show 0 < level n by unfold level; positivity).ne'

/-- The actual test vector is nonzero with squared norm at least one. -/
theorem trial_norm (n : ℕ) : 1 ≤ normSq n F.trialX (F.trialY n) := by
  have h := mass_zero n F.trialX
  rw [F.trial_start,one_pow] at h
  exact h.trans (le_add_of_nonneg_right (mass_nonneg n _))

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
