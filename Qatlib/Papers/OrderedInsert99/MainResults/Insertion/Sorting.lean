/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Insertion.Classical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Sum

@[expose] public section

/-!
# Comparison sorting with the actual 52-position routine
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Insertion

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k j : ℕ}


open Real (logb)

/-- Comparison queries of the recursively inserted list, including padding. -/
def budget (n : ℕ) := ∑ i ∈ range n, cost (i+1)

theorem sort_budget {α : Type*} [LinearOrder α] (xs : List α) :
    sortWithSearch base xs = (xs.insertionSort (· ≤ ·), budget xs.length) := by
  simp only [sort_with_search_eq base (by decide), budget, cost, charge]

theorem sum_log (n : ℕ) :
    ∑ i ∈ range n, logb 2 ((i+1:ℕ):ℝ) = logb 2 (n.factorial:ℝ) := by
  simp only [logb, Nat.cast_add, Nat.cast_one, ← sum_div, Real.sum_log_add_one_eq_log_factorial]

/-- Summing the exact charge gives a linear additive error around the
leading coefficient times log₂(n!). -/
theorem aggregate (n : ℕ) :
    rate * logb 2 (n.factorial:ℝ) ≤ budget n ∧
    (budget n:ℝ) ≤ rate * logb 2 (n.factorial:ℝ) + 3*n := by
  rw [← sum_log, mul_sum, budget, Nat.cast_sum]
  constructor
  · apply sum_le_sum
    intro i _
    exact (rounding (by omega : 1 ≤ i+1)).1
  · rw [show 3*(n:ℝ) = ∑ _ ∈ range n, (3:ℝ) by simp [mul_comm], ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact (rounding (by omega : 1 ≤ i+1)).2.le

theorem scaled_upper (hn : 4096 ≤ n) :
    (budget n:ℝ) < 95/100 * logb 2 (n.factorial:ℝ) := by
  have hx := large hn
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf : 10*(n:ℝ) ≤ logb 2 (n.factorial:ℝ) := by
    linarith only [factorial_lower (n := n) (by omega), mul_le_mul_of_nonneg_left hx hp.le]
  have he := mul_le_mul_of_nonneg_right rate_lt.le (by linarith : 0 ≤ logb 2 (n.factorial:ℝ))
  linarith only [he, (aggregate n).2, hf, hp]

/-- The quantum procedure costs strictly less than 95% of any fixed
worst-case binary budget that distinguishes all permutations. -/
theorem compare_sort {α : Type*} [LinearOrder α] (xs : List α) (hn : 4096 ≤ xs.length)
    (f : Equiv.Perm (Fin xs.length) → Fin k → Bool) (hf : Function.Injective f) :
    100 * (sortWithSearch base xs).2 < 95*k := by
  rw [sort_budget]
  change 100 * budget xs.length < 95 * k
  have h : (100:ℝ) * budget xs.length < 95*k := by
    linarith only [scaled_upper hn, permutation_bound f hf]
  exact_mod_cast h

end Qatlib.Papers.OrderedInsert99.MainResults.Insertion
