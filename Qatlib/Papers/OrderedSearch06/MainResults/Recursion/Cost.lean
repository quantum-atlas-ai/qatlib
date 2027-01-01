/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Recursion.Search
public import Qatlib.Papers.OrderedInsert99.MainResults.Insertion.Sorting

@[expose] public section

/-!
# Finite rounding and sorting comparison bounds for every feasible size
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Recursion

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {b n k : ℕ} [NeZero b]

open Real (logb)

/-- Leading comparison count per bit of address space. -/
def rate (b k : ℕ) : ℝ := k / logb 2 b

omit [NeZero b] in
/-- Change the logarithm base without losing the number of queries at
each invocation of the short algorithm. -/
theorem log_change (hb : 1 < b) (k : ℕ) (x : ℝ) :
    rate b k * logb 2 x = k * logb b x := by
  have h₁ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂ : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  unfold rate logb
  field_simp

omit [NeZero b] in
/-- The ceiling contributes at most one additional level, regardless
of the number of positions. -/
theorem rounding (hb : 1 < b) (k : ℕ) (hn : 1 ≤ n) :
    rate b k * logb 2 n ≤ recursiveQueryCount k b n ∧
      (recursiveQueryCount k b n:ℝ) ≤ rate b k * logb 2 n + k := by
  have hx : 0 ≤ logb (b:ℝ) (n:ℝ) :=
    Real.logb_nonneg (by exact_mod_cast hb) (by exact_mod_cast hn)
  have he := Real.natCeil_logb_natCast b n
  rw [log_change hb,recursiveQueryCount,← he]
  push_cast
  constructor
  · exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  · simpa [mul_add] using mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hx).le
      (Nat.cast_nonneg k : (0:ℝ) ≤ k)

/-- The total charged comparison count lies between the information-scale
expression and that expression plus k times the input length. -/
theorem aggregate {α : Type*} [LinearOrder α] (h : PaperSDP b k)
    (hb : 1 < b) (xs : List α) :
    let q := (sortWithSearch (procedure h) xs).2
    let x := rate b k * logb 2 (xs.length.factorial : ℝ)
    x ≤ q ∧ (q:ℝ) ≤ x+k*xs.length := by
  dsimp only
  rw [← Insertion.sum_log,Finset.mul_sum,sort_with_search_eq _ hb,queries,Nat.cast_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact (rounding hb k (n := i+1) (by omega)).1
  · rw [show (k:ℝ)*xs.length = ∑ _ ∈ Finset.range xs.length, (k:ℝ) by simp [mul_comm],
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (rounding hb k (n := i+1) (by omega)).2

end Qatlib.Papers.OrderedSearch06.MainResults.Recursion
