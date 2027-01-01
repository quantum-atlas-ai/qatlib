/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Insertion.Original
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.RecursiveSearch.CountedInsertion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From three coherent comparisons to insertion and sorting at every length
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



/-- The ideal measured comparison routine from the 52-position circuit.
All positive-probability outcomes of an invocation give the same gap. -/
def base : ExactThresholdRoutine 52 := (base_exists Certificate.three_queries).choose

theorem charge : base.queries = 3 := (base_exists Certificate.three_queries).choose_spec

/-- Exact gap and exact charge for every list length, with the right-hand
sentinel used for padding. -/
theorem gap (oracle : Fin n → Bool) (t : Fin (n+1))
    (h : ∀ i, oracle i = decide (i.val < t.val)) :
    findGap base oracle = (t.val, 3 * Nat.clog 52 (n+1)) := by
  rw [find_gap_exact base (by decide) oracle t h, charge]

theorem power {d : ℕ} (hd : n + 1 = 52 ^ d) (oracle : Fin n → Bool) (t : Fin (n+1))
    (h : ∀ i, oracle i = decide (i.val < t.val)) :
    findGap base oracle = (t.val, 3*d) ∧
    ((findGap base oracle).2 : ℝ) = 3 / Real.logb 2 52 * Real.logb 2 (n+1) := by
  rw [find_gap_power_exact base (by decide) hd oracle t h, charge]
  refine ⟨rfl, ?_⟩
  have he : (n:ℝ) + 1 = (52:ℝ)^d := by exact_mod_cast hd
  rw [he]
  exact query_growth_52 d

variable {α : Type*} [LinearOrder α]

/-- Strict comparison selects the leftmost gap before an equal key. -/
theorem insert (x : α) (xs : List α) (hs : xs.Pairwise (· ≤ ·)) :
    insertWithSearch base x xs =
      (xs.orderedInsert (· ≤ ·) x, 3 * Nat.clog 52 (xs.length + 1)) := by
  rw [insert_with_search_eq base (by decide) x xs hs, charge]

/-- The count charges comparison queries. It excludes address computation,
data movement and classical list operations. -/
theorem sort (xs : List α) :
    (sortWithSearch base xs).1.Pairwise (· ≤ ·) ∧
    (sortWithSearch base xs).1.Perm xs ∧
    (sortWithSearch base xs).2 ≤ 3 * xs.length * Nat.clog 52 xs.length :=
  sort_with_search_correct base (by decide) charge.le xs

end Qatlib.Papers.OrderedInsert99.MainResults.Insertion
