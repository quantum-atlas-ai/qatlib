/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Probes.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Counting the target sets that survive a classical prefix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Probes

open scoped Classical
open Finset

variable {N P Q k t : ℕ}


/-- The surviving t-subsets are exactly the ones in the complement
of the distinct addresses probed so far. -/
theorem misses (S : Finset (Fin N)) (t : ℕ) :
    (tables N t).filter (fun A => Disjoint A S) = powersetCard t Sᶜ := by
  ext A
  simp only [mem_filter,tables,mem_powersetCard,subset_univ,true_and]
  constructor
  · rintro ⟨h,hd⟩
    exact ⟨fun i hi => mem_compl.mpr (disjoint_left.mp hd hi),h⟩
  · rintro ⟨hd,h⟩
    exact ⟨h,disjoint_left.mpr fun i hi => mem_compl.mp (hd hi)⟩

theorem count_by_time (u : ℕ → Fin N) (t : ℕ) :
    ∑ A ∈ tables N t, probes u A =
      ∑ k ∈ range N, (N - (seen u k).card).choose t := by
  unfold probes
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter,misses]
  simp [card_powersetCard,card_compl]

private theorem hockey (N : ℕ) (ht : 0 < t) :
    ∑ k ∈ range N, (N-k).choose t = (N+1).choose (t+1) := by
  have h (n : ℕ) : ∑ i ∈ range n, (i+1).choose t = (n+1).choose (t+1) := by
    induction n with
    | zero => simp [Nat.choose_eq_zero_of_lt (show 0+1 < t+1 by omega)]
    | succ n ih =>
      rw [sum_range_succ,ih,Nat.choose_succ_succ (n+1),add_comm]
  rw [← h,← sum_range_reflect (fun i => (i+1).choose t)]
  apply sum_congr rfl
  intro i hi
  rw [show N-1-i+1 = N-i by have := mem_range.mp hi; omega]

/-- Even after truncating the running time to N, every deterministic
strategy has mean at least (N+1)/(t+1) on a uniform t-subset.
This is the unnormalized count. -/
theorem all_orders (u : ℕ → Fin N) (ht : 0 < t) :
    (N+1).choose (t+1) ≤ ∑ A ∈ tables N t, probes u A := by
  rw [count_by_time,← hockey N ht]
  exact sum_le_sum fun k _ => Nat.choose_le_choose _ (Nat.sub_le_sub_left (seen_le u k) _)

/-- An order without replacement attains the lower bound in the
uniform-target experiment. -/
theorem distinct (u : ℕ → Fin N) (ht : 0 < t)
    (hu : ∀ k ≤ N, (seen u k).card = k) :
    ∑ A ∈ tables N t, probes u A = (N+1).choose (t+1) := by
  rw [count_by_time,← hockey N ht]
  apply sum_congr rfl
  intro k hk
  rw [hu k (mem_range.mp hk).le]

end Qatlib.Papers.QSearchBoyer98.MainResults.Probes
