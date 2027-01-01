/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Condition
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selecting the first real width that reaches the critical value
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

/-- Width before applying the cap, in normalized units. -/
def nominal (p : Parameters) (k : ℕ) := (6/5:ℝ)^k * scale p

/-- The first exponent with real width at least one critical width. -/
def Crossing (p : Parameters) (L : ℕ) : Prop :=
  1 ≤ nominal p L ∧ ∀ i : ℕ, i < L → nominal p i < 1

/-- The normalized expectation of iterations in all L preceding rounds
when they have all failed. -/
def past (p : Parameters) (L : ℕ) := ∑ i ∈ Finset.range L, sunk p (nominal p i)

theorem nominal_first (p : Parameters) : nominal p 0 = scale p := by
  rw [nominal,pow_zero,one_mul]

theorem nominal_step (p : Parameters) (i : ℕ) :
    nominal p (i+1) = 1.2*nominal p i := by
  unfold nominal
  rw [pow_succ]
  ring

theorem nominal_ge (p : Parameters) (i : ℕ) : scale p ≤ nominal p i :=
  le_mul_of_one_le_left (scale_pos p).le (one_le_pow₀ (by norm_num))

theorem exists_crossing (p : Parameters) : ∃ L : ℕ, Crossing p L := by
  have h : ∃ n : ℕ, 1 ≤ nominal p n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/scale p) (show (1:ℝ) < 6/5 by norm_num)
    exact ⟨n,((div_lt_iff₀ (scale_pos p)).mp hn).le⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  intro i hi
  exact lt_of_not_ge (Nat.find_min h hi)

theorem ceiling {L : ℕ} (h : Crossing p L) : nominal p L ≤ 1.2 := by
  cases L with
  | zero => rw [nominal_first]; linarith [scale_le p]
  | succ L =>
    rw [nominal_step]
    linarith only [h.2 L (by omega)]

/-- This characterizes the crossing by the two adjacent powers. -/
theorem crossing_iff {L : ℕ} : Crossing p L ↔
    1/scale p ≤ (6/5:ℝ)^L ∧ ∀ j : ℕ, j < L → (6/5:ℝ)^j < 1/scale p := by
  simp only [Crossing,nominal,div_le_iff₀ (scale_pos p),lt_div_iff₀ (scale_pos p)]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
