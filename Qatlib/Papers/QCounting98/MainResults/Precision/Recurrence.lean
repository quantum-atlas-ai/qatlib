/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.RoughFailure.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A denominator obstruction to exact unrounded output on a single marked address
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Precision

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.RoughFailure
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical

variable {N P t : ℕ} {v : ℝ}

/-- The scaled cosine recurrence when `2 cos θ = 7/4`. -/
def numerator : ℕ → ℤ
  | 0 => 2
  | 1 => 7
  | n+2 => 7 * numerator (n+1) - 16 * numerator n

theorem odd (n : ℕ) : Odd (numerator (n+1)) := by
  induction n with
  | zero => exact ⟨3, by norm_num [numerator]⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨7*k-8*numerator n+3, ?_⟩
    rw [numerator, hk]
    ring

/-- At every positive step the cosine has a nontrivial power of two
in its reduced denominator. -/
theorem scaled (θ : ℝ) (hθ : 2 * cos θ = 7/4) (n : ℕ) :
    (numerator n : ℝ) = 4^n * (2*cos (n*θ)) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [numerator]
  | one => norm_num [numerator]; linarith
  | more n h₀ h₁ =>
    have he : cos (((n:ℝ)+2)*θ) + cos ((n:ℝ)*θ) =
        2*cos (((n:ℝ)+1)*θ) * cos θ := by
      have h := Real.cos_add_cos (((n:ℝ)+2)*θ) ((n:ℝ)*θ)
      rw [show (((n:ℝ)+2)*θ + (n:ℝ)*θ)/2 = ((n:ℝ)+1)*θ by ring,
        show (((n:ℝ)+2)*θ - (n:ℝ)*θ)/2 = θ by ring] at h
      exact h
    rw [numerator]
    push_cast
    rw [h₀, h₁, pow_succ, pow_succ, pow_succ]
    push_cast
    linear_combination -32*(4:ℝ)^n*he - 32*(4:ℝ)^n*cos (((n:ℝ)+1)*θ)*hθ

/-- No positive multiple of this angle can be an integer number of turns. -/
theorem no_turn (θ : ℝ) (hθ : 2 * cos θ = 7/4) (hp : 0 < P) :
    cos (P*θ) ≠ 1 := by
  intro h
  have he := scaled θ hθ P
  rw [h, mul_one, mul_comm] at he
  have hz : numerator P = 2*4^P := by exact_mod_cast he
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have ho : Odd ((2:ℤ)*4^(n+1)) := hz ▸ odd n
  exact (Int.not_even_iff_odd.mpr ho) (even_two_mul _)

end Qatlib.Papers.QCounting98.MainResults.Precision
