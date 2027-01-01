/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Results.Leading
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact charged counts for the scalable ordered-search and sorting algorithms
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Results

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n : ℕ}
open Recursion
open Real (logb)

/-- The exact comparison count with the last level padded. -/
def charged (N : ℕ) := recursiveQueryCount 4 605 N

/-- The query count of the actual procedure has rounding error of at
most four calls from (40), uniformly over the input. -/
theorem search_all (o : Fin n → Bool) (t : Fin (n+1))
    (he : ∀ i, o i = decide (i.val < t.val)) :
    let q := findGap base o
    let x := searchQueryBound (n+1)
    q = (t.val,charged (n+1)) ∧ x ≤ q.2 ∧ (q.2:ℝ) ≤ x+4 := by
  have h := Recursion.search Four.feasible (by decide) o t he
  have hs := rounding (by decide : 1 < 605) 4 (by omega : 1 ≤ n+1)
  dsimp only [base,charged]
  rw [h,← formula]
  push_cast at hs
  exact ⟨rfl,hs⟩

/-- At powers of 605 the real expression is the integer count exactly. -/
theorem search_power (o : Fin n → Bool) (t : Fin (n+1))
    (he : ∀ i, o i = decide (i.val < t.val)) {m : ℕ} (hm : n+1 = 605^m) :
    findGap base o = (t.val,4*m) ∧
      ((findGap base o).2:ℝ) = searchQueryBound ((n:ℝ)+1) := by
  have hh : (n:ℝ)+1 = 605^m := by exact_mod_cast hm
  rw [base,Recursion.power Four.feasible (by decide) o t he hm,hh,searchQueryBound_pow]
  simp

/-- Insertion sort uses at most 4N times the ceiling of the logarithm.
The sum of the true per-insertion charges has explicit leading term and
a linear additive allowance. -/
theorem sorting {α : Type*} [LinearOrder α] (xs : List α) :
    let res := sortWithSearch base xs
    let N := xs.length
    let x := coefficient * logb 2 (N.factorial:ℝ)
    res.1.Pairwise (· ≤ ·) ∧ res.1.Perm xs ∧
      res.2 = ∑ i ∈ Finset.range N, charged (i+1) ∧
      res.2 ≤ 4*N*Nat.clog 605 N ∧ x ≤ res.2 ∧ (res.2:ℝ) ≤ x+4*N := by
  obtain ⟨hl,hp,he,hc⟩ := Recursion.sort Four.feasible (by decide) xs
  have hh := aggregate Four.feasible (by decide) xs
  push_cast at hh
  exact ⟨hl,hp,he,hc,hh⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Results
