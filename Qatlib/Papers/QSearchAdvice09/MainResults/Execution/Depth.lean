/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Decision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lower bounds for classical advice search

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Deterministic
variable {n : ℕ}

/-- Cost of scanning from the most likely position until either a hit
or elimination of every other label. -/
def rankCost (x : Fin n) := min (x.val+1) (n-1)

/-- Among the first m labels, no valid tree has more reports completed
at time j than the sorted scan with an inferred last label. -/
theorem early {t : Tree n} (ht : Valid t) {m : ℕ} (hm : m ≤ n)
    {j : ℕ} (hj : j < n-1) :
    ((front n m).filter (fun x => (run t (some x)).2 ≤ j)).card ≤
      ((front n m).filter (fun x => rankCost x ≤ j)).card := by
  have hcover : (front n m).filter (fun x => (run t (some x)).2 ≤ j) ⊆ trail t j :=
    fun x hx => must_probe ht (by omega) x (mem_filter.mp hx).2
  have hall : front n (min j m) ⊆ (front n m).filter (fun x => rankCost x ≤ j) := by
    intro i hi
    have hh := (mem_front _).mp hi
    exact mem_filter.mpr ⟨(mem_front _).mpr (by omega),by unfold rankCost;omega⟩
  refine le_trans ?_ (card_le_card hall)
  rw [front_card (by omega : min j m ≤ n)]
  refine le_min ((card_le_card hcover).trans (trail_bound t j)) ?_
  exact (card_filter_le _ _).trans_eq (front_card hm)

/-- Truncated query costs are exact sums of tail populations. -/
theorem tails (S : Finset (Fin n)) (d : Fin n → ℕ) (k : ℕ) :
    ∑ x ∈ S, min (d x) k = ∑ j ∈ Finset.range k, (S.filter (fun x => j < d x)).card := by
  have hb (j : ℕ) : (S.filter (fun x => j < d x)).card =
      ∑ x ∈ S, if j < d x then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hb]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  have he : (Finset.range k).filter (fun j => j < d i) = Finset.range (min (d i) k) := by
    ext j
    simp [lt_min_iff,and_comm]
  simp [he]

/-- The sorted scan minimizes the sum of times over each prefix. -/
theorem prefix_lower {t : Tree n} (ht : Valid t) {m : ℕ} (hm : m ≤ n) :
    ∑ x ∈ front n m, rankCost x ≤ ∑ x ∈ front n m, (run t (some x)).2 := by
  have hc (x : Fin n) : min (rankCost x) (n-1) = rankCost x :=
    min_eq_left (min_le_right _ _)
  calc
    _ = ∑ x ∈ front n m, min (rankCost x) (n-1) := by simp only [hc]
    _ ≤ ∑ x ∈ front n m, min (run t (some x)).2 (n-1) := by
      rw [tails _ rankCost,tails _ (fun x => (run t (some x)).2)]
      apply sum_le_sum
      intro j hj
      have hh := early ht hm (mem_range.mp hj)
      have ha := card_filter_add_card_filter_not (s := front n m)
        (fun x => rankCost x ≤ j)
      have hb := card_filter_add_card_filter_not (s := front n m)
        (fun x => (run t (some x)).2 ≤ j)
      simp only [not_le] at ha hb
      omega
    _ ≤ _ := sum_le_sum (fun _ _ => min_le_left _ _)

/-- Every valid decision tree costs at least the weighted rank
with the unqueried final location accounted for. -/
theorem lower {t : Tree n} (ht : Valid t) {p : Fin n → ℝ}
    (hp : IsProbDist n p) (ho : Antitone p) :
    average p (fun i => rankCost i) ≤ average p (fun i => (run t (some i)).2) := by
  refine by_prefix hp ho fun k hk => ?_
  exact_mod_cast prefix_lower ht hk

end Deterministic

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
