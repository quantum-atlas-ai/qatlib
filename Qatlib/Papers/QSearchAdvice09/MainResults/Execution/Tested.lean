/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mandatory confirmation as the precise variant realizing Equation (1)

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset

namespace Deterministic
variable {n m : ℕ}

/-- A stricter convention for comparison with Eq. (1). The reported
label itself must have been queried before the answer. Its first query
is necessarily on the all-negative path, including the query itself. -/
def Tested (t : Tree n) : Prop :=
  Valid t ∧ ∀ x j, (run t (some x)).2 ≤ j → x ∈ trail t j

private theorem probes (k : ℕ) (hk : k ≤ n) (x : Fin (n+1))
    (hx : n-k ≤ x.val) (j : ℕ) (hj : x.val < (n-k)+j) :
    x ∈ trail (scan n true k) j := by
  induction k generalizing j with
  | zero =>
    have he : x = Fin.last n := Fin.ext (by rw [Fin.val_last];omega)
    cases j with
    | zero => omega
    | succ j => simp [he,scan,trail]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [scan,trail,mem_insert]
      by_cases h : x.val = n-(k+1)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (ih (by omega) (by omega) j (by omega))

theorem scan_tested (n : ℕ) : Tested (scan n true n) := by
  refine ⟨scan_valid n true,fun x j h => ?_⟩
  rw [scan_test] at h
  exact probes n le_rfl x (by omega) j (by simpa using h)

theorem tested_prefix {t : Tree n} (ht : Tested t) (hm : m ≤ n) :
    ∑ x ∈ front n m, (x.val+1) ≤ ∑ x ∈ front n m, (run t (some x)).2 := by
  have hc (x : Fin n) : min (x.val+1) n = x.val+1 := min_eq_left x.isLt
  calc
    _ = ∑ x ∈ front n m, min (x.val+1) n := by simp only [hc]
    _ ≤ ∑ x ∈ front n m, min (run t (some x)).2 n := by
      rw [tails _ (fun x => x.val+1),tails _ (fun x => (run t (some x)).2)]
      refine sum_le_sum fun j _ => ?_
      have hs : (front n m).filter (fun x => (run t (some x)).2 ≤ j) ⊆ trail t j :=
        fun x hx => ht.2 x j (mem_filter.mp hx).2
      have he : (front n m).filter (fun x => x.val+1 ≤ j) = front n (min j m) := by
        ext i
        simp only [mem_filter,mem_front]
        omega
      have ha := card_filter_add_card_filter_not (s := front n m)
        (fun x => x.val+1 ≤ j)
      have hb := card_filter_add_card_filter_not (s := front n m)
        (fun x => (run t (some x)).2 ≤ j)
      have hh := (card_le_card hs).trans (trail_bound t j)
      rw [he,front_card (by omega : min j m ≤ n),front_card hm] at ha
      rw [front_card hm] at hb
      simp only [not_le] at ha hb
      omega
    _ ≤ _ := sum_le_sum fun _ _ => min_le_left _ _

/-- With mandatory confirmation, precisely the printed rank sum is optimal. -/
theorem tested_least {p : Fin (n+1) → ℝ} (hp : IsProbDist (n+1) p) (ho : Antitone p) :
    IsLeast {v | ∃ t, Tested t ∧ charge p t = v} (classicalAverageQueries p) := by
  refine ⟨⟨_,scan_tested n,testing p⟩,?_⟩
  rintro r ⟨t,ht,rfl⟩
  have h : average p (fun i => (↑(i.val+1) : ℝ)) ≤ charge p t := by
    refine by_prefix hp ho fun j hj => ?_
    exact_mod_cast tested_prefix ht hj
  simpa [average,classicalAverageQueries] using h

end Deterministic

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
