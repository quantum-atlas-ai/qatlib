/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.AverageQueries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geometric prices without a singular denominator at failure one

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

/-- Finite geometric price. The empty sum is zero. -/
def series (x : ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, x ^ j

/-- One additional term at the upper end. -/
theorem longer (x : ℝ) (n : ℕ) : series x (n+1) = series x n + x^n :=
  Finset.sum_range_succ _ _

/-- An empty schedule costs nothing. -/
theorem empty (x : ℝ) : series x 0 = 0 := by simp [series]

/-- No early termination occurs for x=1. -/
theorem fails (n : ℕ) : series 1 n = n := by simp [series]

/-- Success at the first draw. -/
theorem immediately (n : ℕ) : series 0 (n+1) = 1 := by
  rw [series,Finset.sum_range_succ']
  simp

/-- The polynomial identity remains true at x=1. -/
theorem clear_denominator (x : ℝ) (n : ℕ) :
    (1-x) * series x n = 1 - x^n := by
  induction n with
  | zero => simp [empty]
  | succ n ih =>
    rw [longer,mul_add,ih,pow_succ]
    ring

/-- Quotient form away from the singular endpoint. -/
theorem quotient {x : ℝ} (h : x ≠ 1) (n : ℕ) :
    series x n = (1 - x^n)/(1-x) := by
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm h)),mul_comm,clear_denominator]

/-- Group successive even and odd powers to count pairs of independent trials. -/
theorem pairs (x : ℝ) (n : ℕ) : series x (2*n) = (1+x) * series (x^2) n := by
  induction n with
  | zero => simp [empty]
  | succ n ih =>
    rw [Nat.mul_succ,longer,longer,ih,longer,pow_succ,pow_mul]
    ring

/-- The series is monotone in the miss probability on the full positive ray. -/
theorem monotone {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (n : ℕ) :
    series x n ≤ series y n :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ hx hy _

/-- Adding a trial to the front gives a recurrence valid at both endpoints. -/
theorem front (x : ℝ) (n : ℕ) : series x (n+1) = 1 + x * series x n := by
  rw [longer]
  linarith only [clear_denominator x n]

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
