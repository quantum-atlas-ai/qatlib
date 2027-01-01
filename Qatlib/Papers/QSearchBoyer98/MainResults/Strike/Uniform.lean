/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A high-probability budget for reporting every marked address
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount


/-- A deterministic scale used to bound the random running time.
It is used only in the estimate of the tail. -/
def scale (N t : ℕ) (q : ℝ) := (80*q+152)*sqrt N*max 1 (sqrt t)

theorem scale_pos (hN : 0 < N) (t : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    0 < scale N t q := by
  have hp : 0 < q := by linarith
  unfold scale
  positivity

/-- The actual horizon has enough calls to remove every solution even
if the entire table is marked. -/
theorem enough (A : Finset (Fin N)) : (A \ ∅).card < N+1 := by
  rw [Finset.sdiff_empty]
  exact Nat.lt_succ_of_le ((Finset.card_le_univ A).trans_eq (Fintype.card_fin N))

/-- Expected data lookups including the final timeout, uniformly over
all certified solution sets. -/
theorem expected (hN : 0 < N) (A : Finset (Fin N)) {q : ℝ} (hq : 1 ≤ q) :
    enumerate A (budget N q) (fun _ d => d) ≤ scale N A.card q := by
  have h := bound hN (by linarith : 0 < q) A (N+1) (Finset.empty_subset A) (enough A)
    (u := 0) (zero_le_one) (le_refl (0:ℝ)) (F := fun _ d => d)
    (by intros; simp)
  simp only [zero_mul,zero_add,one_mul,Finset.sdiff_empty] at h
  exact h.trans (price_le hN hq A.card)

/-- Failure in the stronger sense of missing any solution or exceeding the
budget in this same execution. -/
def bad (A : Finset (Fin N)) (q : ℝ) (R : Finset (Fin N)) (d : ℕ) : ℝ :=
  if R = A ∧ (d:ℝ) ≤ q*scale N A.card q then 0 else 1

/-- With probability loss at most 2/q⁴ + 1/q we return the entire solution
set using at most q times the expected-cost bound. -/
theorem high (hN : 0 < N) (A : Finset (Fin N)) {q : ℝ} (hq : 1 ≤ q) :
    enumerate A (budget N q) (bad A q) ≤ 2/q^4 + 1/q := by
  have hp : 0 < q := by linarith
  let L := scale N A.card q
  have hl : 0 < L := scale_pos hN A.card hq
  let a := 1/(q*L)
  have ha : 0 ≤ a := by unfold a;positivity
  have h := bound hN hp A (N+1) (Finset.empty_subset A)
    (enough A) (u := 0) ha zero_le_one (F := bad A q) (by
      intro R _ _ d
      have h₀ := mul_nonneg ha (Nat.cast_nonneg d)
      by_cases hR : R = A
      · simp only [bad,hR,true_and,ite_true,zero_add]
        split
        · exact h₀
        · rename_i hd
          have he : q*L < d := not_le.mp hd
          unfold a
          rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
          exact he.le
      · simp [bad,hR,h₀])
  change enumerate A (budget N q) (bad A q) ≤ _
  simp only [one_mul,add_zero,Finset.sdiff_empty] at h
  refine h.trans (add_le_add (loss_le q _) ?_)
  have he : a*L = 1/q := by unfold a;field_simp
  rw [← he]
  exact mul_le_mul_of_nonneg_left (price_le hN hq _) ha

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
