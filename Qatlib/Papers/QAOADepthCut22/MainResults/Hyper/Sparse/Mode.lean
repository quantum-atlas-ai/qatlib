/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An elementary lower bound on the Poisson mass at an integer mean

The sequence n·Pr[Poisson(n)=n] is nondecreasing. This polynomial loss
is enough to condition three independent counts in the sparse model.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Real

/-- Probability mass of count j under a Poisson law of integer mean n. -/
def poisson (n j : ℕ) : ℝ := exp (-(n:ℝ)) * (n:ℝ)^j / j.factorial

/-- This includes the count zero at zero mean. -/
theorem poisson_nonneg (n j : ℕ) : 0 ≤ poisson n j := by
  unfold poisson
  positivity

/-- The elementary exponential inequality at −1/(n+1), raised to
the power n+1. -/
theorem mode_power (n : ℕ) :
    (n:ℝ)^(n+1) ≤ exp (-1) * ((n:ℝ)+1)^(n+1) := by
  have h : (n:ℝ) / ((n:ℝ)+1) ≤ exp (-1/((n:ℝ)+1)) := by
    refine le_trans (le_of_eq ?_) (add_one_le_exp _)
    field_simp
    ring
  have hs := pow_le_pow_left₀ (by positivity) h (n+1)
  rw [← exp_nat_mul,div_pow,show ((n+1:ℕ):ℝ) * (-1 / ((n:ℝ)+1)) = -1 by
    push_cast
    field_simp] at hs
  exact (div_le_iff₀ (by positivity)).mp hs

/-- Consecutive Poisson modes have a comparison sufficient for a
reciprocal lower bound. -/
theorem mode_step (n : ℕ) :
    (n:ℝ) * poisson n n ≤ ((n:ℝ)+1) * poisson (n+1) (n+1) := by
  have h := mode_power n
  rw [pow_succ (n:ℝ)] at h
  unfold poisson
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,neg_add,exp_add]
  field_simp
  linarith only [h]

/-- A single zero or positive integer mean can be conditioned on its
exact count at a cost of at most e(n+1). -/
theorem mode (n : ℕ) : 1 ≤ exp 1 * ((n:ℝ)+1) * poisson n n := by
  cases n with
  | zero =>
    simp [poisson]
  | succ n =>
    have h (j : ℕ) : exp (-1) ≤ ((j+1:ℕ):ℝ) * poisson (j+1) (j+1) := by
      induction j with
      | zero => simp [poisson]
      | succ j ih =>
        refine ih.trans ?_
        simpa only [Nat.cast_add,Nat.cast_one] using mode_step (j+1)
    calc
      1 = exp 1 * exp (-1) := by rw [← exp_add];simp
      _ ≤ exp 1 * (((n+1:ℕ):ℝ) * poisson (n+1) (n+1)) :=
        mul_le_mul_of_nonneg_left (h n) (exp_pos _).le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (exp_pos _).le)
          (poisson_nonneg _ _)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
