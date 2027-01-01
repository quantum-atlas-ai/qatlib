/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Timeout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite retry block driven only by verified search outcomes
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


/-- A payoff on the first verified index, or timeout, and the accumulated
lookup count. -/
abbrev Pay (N : ℕ) := Option (Fin N) → ℕ → ℝ

/-- Run at most r capped searches on the current residual predicate.
Timeout restarts from a fresh state. Any verified index stops this block.
This finite-sum semantics evaluates an arbitrary terminal payoff. -/
def block (A : Finset (Fin N)) (B : ℕ) : ℕ → Pay N → ℝ
  | 0, F => F none 0
  | r+1, F =>
      miss A B * block A B r (fun o d => F o (B+d)) +
      ∑ x ∈ early N B, weight A x * F (some (TerminalOutput x)) (time x)

variable (A : Finset (Fin N)) (B r : ℕ)

/-- A direct normalization check for every finite retry limit. -/
theorem constant (z : ℝ) : block A B r (fun _ _ => z) = z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [block,ih,← Finset.sum_mul,miss]
    ring

/-- When no solutions remain the timer expires r times, with no false
report. -/
theorem last (hN : 0 < N) (F : Pay N) :
    block (∅ : Finset (Fin N)) B r F = F none (r*B) := by
  induction r generalizing F with
  | zero => simp [block]
  | succ r ih =>
    rw [block,empty_miss B hN,ih]
    simp [empty_weight hN,Nat.succ_mul,add_comm]

/-- Exactly r independent expirations are needed to conclude there is
no further index. -/
theorem all_expired :
    block A B r (fun o _ => if o.isSome then 0 else 1) = miss A B ^ r := by
  induction r with
  | zero => simp [block]
  | succ r ih => simp [block,ih,pow_succ']

/-- Only verified outputs can influence the result of a block. -/
theorem monotone (hN : 0 < N) {F G : Pay N}
    (ht : ∀ d, F none d ≤ G none d)
    (hi : ∀ i ∈ A, ∀ d, F (some i) d ≤ G (some i) d) :
    block A B r F ≤ block A B r G := by
  induction r generalizing F G with
  | zero => exact ht _
  | succ r ih =>
    rw [block,block]
    refine add_le_add (mul_le_mul_of_nonneg_left
      (ih (fun d => ht (B+d)) (fun i h d => hi i h (B+d))) (miss_nonneg A B hN)) ?_
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨hn,he⟩ := verified hN A x
    by_cases hx : TerminalOutput x ∈ A
    · exact mul_le_mul_of_nonneg_left (hi _ hx _) hn
    · simp [he hx]

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
