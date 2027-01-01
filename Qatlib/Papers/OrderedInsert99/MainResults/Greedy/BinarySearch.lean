/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Classical
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.RecursiveSearch.PaddedBlockSearch

@[expose] public section

/-!
# The optimal binary comparison benchmark for uniform insertion gaps
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Qatlib.Concepts.OrderedOracle
open Finset

variable {n k : ℕ}


/-- At most one correctly decoded gap per binary answer string, even if
the questions depend on earlier answers. -/
theorem transcript_bound (trace : Fin (n+1) → Fin k → Bool)
    (readout : (Fin k → Bool) → ℕ) :
    (univ.filter (fun t : Fin (n+1) => readout (trace t) = t.val)).card ≤
      min (n+1) (2^k) := by
  apply le_min
  · exact (card_filter_le _ _).trans_eq (by simp)
  · let s := univ.filter (fun t : Fin (n+1) => readout (trace t) = t.val)
    have hi : Set.InjOn trace (↑s : Set (Fin (n+1))) := by
      intro a ha b hb h
      apply Fin.ext
      exact (mem_filter.mp ha).2.symm.trans ((congrArg readout h).trans (mem_filter.mp hb).2)
    rw [← card_image_of_injOn hi]
    exact (card_le_univ _).trans_eq (by simp)

/-- The decision between the first and the second block asks just the first bit. -/
def binary : ExactThresholdRoutine 2 where
  run o := if o 0 then 1 else 0
  queries := 1
  exactness := by decide

/-- Pad short lists with known answers. On a long list collapse all gaps
from the last representable value onward to that value. -/
def bisection (k : ℕ) (o : Fin n → Bool) : ℕ × ℕ :=
  searchPower binary k (fun i => if i+1 < 2^k then paddedComparisons o i else false)

theorem bisection_run (k : ℕ) (t : Fin (n+1)) :
    bisection k (fun i : Fin n => decide (i.val < t.val)) =
      (min t.val (2^k - 1), k) := by
  have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  unfold bisection
  rw [search_power_exact binary (by decide) _ _ (min t.val (2^k-1)) (by omega)]
  · simp [binary]
  · intro i _
    simp only [paddedComparisons]
    split
    · split
      · exact decide_eq_decide.mpr (by simp; omega)
      · symm; apply decide_eq_false; omega
    · symm; apply decide_eq_false; omega

/-- The matching construction uses actual item comparisons. A query to a
known padding position is charged the same as an item comparison. -/
theorem bisection_count (n k : ℕ) :
    (univ.filter (fun t : Fin (n+1) =>
      (bisection k (fun i : Fin n => decide (i.val < t.val))).1 = t.val)).card =
      min (n+1) (2^k) := by
  let s := univ.filter (fun t : Fin (n+1) =>
    (bisection k (fun i : Fin n => decide (i.val < t.val))).1 = t.val)
  have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  have he : s.image Fin.val = range (min (n+1) (2^k)) := by
    ext i
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h := (mem_filter.mp ht).2
      rw [bisection_run] at h
      dsimp only at h
      omega
    · intro h
      refine ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [bisection_run]
      dsimp only
      omega
  simpa only [card_image_of_injective s Fin.val_injective, card_range] using congrArg card he

/-- The six-comparison classical benchmark at the top right of Table 1
is attainable on every one of the 64 insertion gaps. -/
theorem table_boundary :
    (∀ t : Fin 64, bisection 6 (fun i : Fin 63 => decide (i.val < t.val)) = (t.val, 6)) ∧
    prob 64 6 ≤ 1 := by
  constructor
  · intro t
    rw [bisection_run]
    have h : t.val ≤ 2^6 - 1 := by omega
    rw [min_eq_left h]
  · exact unit_bound _ _

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
