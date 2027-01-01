/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagating correctness and expected lookup cost through retries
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


variable (A : Finset (Fin N)) (B : ℕ)

/-- One capped call's contribution on verified outputs is bounded by
their continuation payoff and the charge for the successful trace. -/
theorem successes (hN : 0 < N) {a v : ℝ} {F : Pay N}
    (hi : ∀ i ∈ A, ∀ d, F (some i) d ≤ v + a*d) :
    ∑ x ∈ early N B, weight A x * F (some (TerminalOutput x)) (time x) ≤
      (1-miss A B)*v + a*(charge A B-miss A B*B) := by
  calc
    _ ≤ ∑ x ∈ early N B, weight A x * (v + a*time x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : TerminalOutput x ∈ A
      · exact mul_le_mul_of_nonneg_left (hi _ hx _) (verified hN A x).1
      · simp [(verified hN A x).2 hx]
    _ = _ := by
      rw [charge,add_sub_cancel_left,Finset.mul_sum,miss,sub_sub_cancel,Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- Retry blocks pay at most r times the unconditioned expected charge,
including the cost of the successful attempt. All failure dependence is
kept in the coefficient of the timeout payoff. -/
theorem affine (hN : 0 < N) (r : ℕ) {a u v : ℝ} (ha : 0 ≤ a) {F : Pay N}
    (ht : ∀ d, F none d ≤ u + a*d)
    (hi : ∀ i ∈ A, ∀ d, F (some i) d ≤ v + a*d) :
    block A B r F ≤ (miss A B)^r*u + (1-(miss A B)^r)*v + a*r*charge A B := by
  induction r generalizing F u v with
  | zero => simpa [block] using ht 0
  | succ r ih =>
    rw [block]
    have hm := miss_nonneg A B hN
    have hx := ih (u := u+a*B) (v := v+a*B) (F := fun o d => F o (B+d))
      (by intro d;simpa [mul_add,add_assoc] using ht (B+d))
      (by intro i h d;simpa [mul_add,add_assoc] using hi i h (B+d))
    have hc := (mul_nonneg hm (Nat.cast_nonneg B : (0:ℝ) ≤ B)).trans (timeouts A B hN)
    refine (add_le_add (mul_le_mul_of_nonneg_left hx hm) (successes A B hN hi)).trans ?_
    rw [pow_succ',Nat.cast_add,Nat.cast_one]
    have hb := mul_nonneg (sub_nonneg.mpr (miss_le A B hN))
      (mul_nonneg (mul_nonneg ha (Nat.cast_nonneg r)) hc)
    linarith only [hb]

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
