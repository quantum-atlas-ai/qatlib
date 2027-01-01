/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.QueryAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact comparison of the averages at a common failure probability

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

/-- The classical rival of a positive quantum budget n+1 uses up to 2(n+1)
tested draws and one untested draw. -/
def rival (ε : ℝ) (n : ℕ) := series ε (2*(n+1))

/-- Signed advantage, scaled by two to leave integer coefficients. -/
def advantage (ε : ℝ) (n : ℕ) := 2 * (rival ε n - balanced ε n)

/-- The final pair in the classical sum. -/
theorem extra_pair (ε : ℝ) (n : ℕ) :
    rival ε n = series ε (2*n) + ε^(2*n) * (1+ε) := by
  rw [rival,Nat.mul_succ,longer,longer,pow_succ]
  ring

/-- The difference between twice the measured budget and the classical average. -/
theorem ratio_identity (ε : ℝ) (n : ℕ) :
    2 * balanced ε n - rival ε n = 2 - ε^(2*n)*(1+ε) := by
  rw [extra_pair,balanced]
  ring

/-- The strict inequality used in the paper excludes an impossible target. -/
theorem twice_iff (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (n : ℕ) :
    rival ε n < 2 * balanced ε n ↔ ε < 1 := by
  rw [← sub_pos,ratio_identity]
  rcases h₁.eq_or_lt with he | he
  · subst ε
    norm_num
  · have ht := mul_le_of_le_one_left (by linarith : 0 ≤ 1+ε) (pow_le_one₀ h₀ h₁ (n:=2*n))
    exact iff_of_true (by linarith) he

/-- Expected calls equal the cap on a one-test budget or a missing target. -/
theorem budget_iff (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (n : ℕ) :
    balanced ε n < (n:ℝ)+1 ↔ 0 < n ∧ ε < 1 := by
  cases n with
  | zero => simp [balanced,empty]
  | succ n =>
    rcases h₁.eq_or_lt with he | he
    · subst ε
      simp [balanced,fails]
      linarith
    · have ht := monotone h₀ h₁ (2*n)
      rw [fails] at ht
      have hs := mul_le_of_le_one_left (by linarith : 0 ≤ 1+ε)
        (pow_le_one₀ h₀ h₁ (n:=2*n))
      refine iff_of_true ?_ ⟨Nat.succ_pos _,he⟩
      change 1 + rival ε n / 2 < _
      rw [extra_pair]
      push_cast at ht ⊢
      linarith

/-- For q=1 strict advantage has precisely one exception. -/
theorem one_test (ε : ℝ) : balanced ε 0 < rival ε 0 ↔ 0 < ε := by
  simp [extra_pair,balanced,empty]

/-- The sign polynomial uses a finite sum and is valid even at ε=1. -/
theorem difference (ε : ℝ) (n : ℕ) :
    advantage ε n = series ε (2*n) + 2*ε^(2*n)*(1+ε) - 2 := by
  rw [advantage,balanced,extra_pair]
  ring

/-- Clearing the denominator introduces a root at ε=1. -/
theorem polynomial (ε : ℝ) (n : ℕ) :
    (1-ε)*advantage ε n = 2*ε + ε^(2*n) - 2*ε^(2*(n+1)) - 1 := by
  rw [difference,Nat.mul_succ,pow_add]
  linarith only [clear_denominator ε (2*n)]

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
