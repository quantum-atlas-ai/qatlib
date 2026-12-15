/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.OrderedOracle.RecursiveSearch.PaddedBlockSearch
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Comparison charges for recursive insertion sort

On a sorted list, comparing each item with an incoming key gives a threshold
oracle on the insertion gaps, including the gap after the last item. Strict
comparison selects the first gap before an equal key. Inserting at the returned
gap implements ordinary insertion sort and yields the finite comparison bill
in [ChildsLandahlParrilo2007], Section IV.

The count is for oracle comparisons in the supplied backend model. List access,
address computation, and updating the sorted list are outside this count.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.OrderedOracle

open scoped BigOperators

variable {α : Type*} [LinearOrder α]

/-- Compare against the list at the supplied index. Earlier elements strictly
less than the key return true. -/
def insertionComparisons (x : α) (xs : List α) (i : Fin xs.length) : Bool :=
  decide (xs[i.val] < x)

/-- A sorted list presents a threshold, and insertion at that threshold agrees
with ordered insertion even when the key already occurs. -/
theorem insertion_comparisons_threshold (x : α) (xs : List α)
    (hs : xs.Pairwise (· ≤ ·)) :
    ∃ t : Fin (xs.length + 1),
      (∀ i : Fin xs.length, insertionComparisons x xs i = decide (i.val < t.val)) ∧
      xs.insertIdx t.val x = xs.orderedInsert (· ≤ ·) x := by
  induction xs with
  | nil =>
    exact ⟨0, fun i => i.elim0, by simp⟩
  | cons y ys ih =>
    have htail := (List.pairwise_cons.mp hs).2
    by_cases hy : y < x
    · obtain ⟨t, ht, hins⟩ := ih htail
      refine ⟨t.succ, ?_, ?_⟩
      · intro i
        cases hval : i.val with
        | zero => simp [insertionComparisons, hval, hy]
        | succ j =>
          have hj : j < ys.length := by
            have hi := i.isLt
            simp only [List.length_cons, hval, Nat.succ_lt_succ_iff] at hi
            exact hi
          simpa [insertionComparisons, hval] using ht ⟨j, hj⟩
      · simp [List.insertIdx_succ_cons, hins, not_le.mpr hy]
    · have hxy : x ≤ y := le_of_not_gt hy
      refine ⟨0, ?_, by simp [hxy]⟩
      intro i
      have hge : x ≤ (y :: ys)[i.val] := by
        have hm : (y :: ys)[i.val] ∈ y :: ys := List.getElem_mem i.isLt
        rcases List.mem_cons.mp hm with he | he
        · rw [he]
          exact hxy
        · exact hxy.trans ((List.pairwise_cons.mp hs).1 _ he)
      simp [insertionComparisons, not_lt.mpr hge]

/-- Locate the insertion gap by recursive search and insert the key there,
returning the updated list and the comparison charge. -/
def insertWithSearch {b : ℕ} (base : ExactThresholdRoutine b) (x : α)
    (xs : List α) : List α × ℕ :=
  let found := findGap base (insertionComparisons x xs)
  (xs.insertIdx found.1 x, found.2)

/-- Insertion into a sorted list is exact and uses the ceiling-logarithmic
number of charged base calls. -/
theorem insert_with_search_eq {b : ℕ} (base : ExactThresholdRoutine b) (hb : 1 < b)
    (x : α) (xs : List α) (hs : xs.Pairwise (· ≤ ·)) :
    insertWithSearch base x xs =
      (xs.orderedInsert (· ≤ ·) x, base.queries * Nat.clog b (xs.length + 1)) := by
  obtain ⟨t, ht, hins⟩ := insertion_comparisons_threshold x xs hs
  simp [insertWithSearch, find_gap_exact base hb _ t ht, hins]

/-- Sort the input by repeatedly inserting into the sorted suffix with
recursive search, accumulating the comparison charge from each insertion. -/
def sortWithSearch {b : ℕ} (base : ExactThresholdRoutine b) : List α → List α × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let sorted := sortWithSearch base xs
    let inserted := insertWithSearch base x sorted.1
    (inserted.1, sorted.2 + inserted.2)

/-- The algorithm returns ordinary insertion sort and the sum of its actual
charged per-insertion counts. -/
theorem sort_with_search_eq {b : ℕ} (base : ExactThresholdRoutine b) (hb : 1 < b)
    (xs : List α) :
    sortWithSearch base xs =
      (xs.insertionSort (· ≤ ·),
        ∑ i ∈ Finset.range xs.length, base.queries * Nat.clog b (i + 1)) := by
  induction xs with
  | nil => simp [sortWithSearch]
  | cons x xs ih =>
    simp only [sortWithSearch, ih, List.insertionSort_cons, List.length_cons,
      Finset.sum_range_succ]
    rw [insert_with_search_eq base hb x _ (List.pairwise_insertionSort _ _)]
    simp [List.length_insertionSort]

/-- The output is a sorted permutation with at most
`k * N * ceil(log_b N)` charged comparisons, for one uniform base budget
`k` and every input length `N`. -/
theorem sort_with_search_correct {b k : ℕ} (base : ExactThresholdRoutine b) (hb : 1 < b)
    (hk : base.queries ≤ k) (xs : List α) :
    (sortWithSearch base xs).1.Pairwise (· ≤ ·) ∧
    (sortWithSearch base xs).1.Perm xs ∧
    (sortWithSearch base xs).2 ≤ k * xs.length * Nat.clog b xs.length := by
  rw [sort_with_search_eq base hb]
  dsimp only
  refine ⟨List.pairwise_insertionSort _ _, List.perm_insertionSort _ _, ?_⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range xs.length, k * Nat.clog b xs.length := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.mul_le_mul hk (Nat.clog_mono_right b (Finset.mem_range.mp hi))
    _ = _ := by simp [Nat.mul_assoc, Nat.mul_left_comm]

end Qatlib.Concepts.OrderedOracle
