/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.History
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Charging terminal histories after the critical exponent
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount
open Real (sin cos)
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Finset I} {p : Parameters}

theorem live_nonneg (hn : 0 < Fintype.card I) (A : Finset I) (i : ℕ) :
    0 ≤ LiveIterationCost A (samples I) i :=
  Finset.sum_nonneg fun h _ => mul_nonneg
    ((search_failure_history_law hn A _ (samples_pos hn) i).1 h) (by positivity)

theorem terminal_nonneg (hn : 0 < Fintype.card I) (A : Finset I) (i : ℕ) :
    0 ≤ TerminalIterationCost A (samples I) i :=
  Finset.sum_nonneg fun x _ => mul_nonneg
    ((search_terminal_stage_law hn A _ (samples_pos hn) i).1 x).1 (by positivity)

/-- At a finite cutoff the successful terminal histories carry at most
the live cost at the starting index plus the charges of all attempts
reached between the two indices. -/
theorem flow (hn : 0 < Fintype.card I) (hp : Models p A) (L n : ℕ) :
    scale p * (∑ k ∈ Finset.range n, TerminalIterationCost A (samples I) (L+k)) ≤
      scale p * LiveIterationCost A (samples I) L +
      RetryReach A (samples I) L * future p (actual I p L) n := by
  induction n generalizing L with
  | zero =>
    simpa only [Finset.range_zero,Finset.sum_empty,mul_zero,future,add_zero] using
      (mul_nonneg (scale_pos p).le (live_nonneg hn A L))
  | succ n ih =>
    have h := ih (L+1)
    have he := search_iteration_cost_flow hn A _ (samples_pos hn) L
    rw [recur,actual_step hp] at h
    have hstep (k : ℕ) : L+(k+1) = L+1+k := by omega
    rw [Finset.sum_range_succ',future,(trial hn hp L).1,(trial hn hp L).2]
    rw [Nat.add_zero,Finset.sum_congr rfl
      (show ∀ k ∈ Finset.range n, TerminalIterationCost A (samples I) (L+(k+1)) =
        TerminalIterationCost A (samples I) (L+1+k) from fun k _ => by rw [hstep k])]
    linarith only [h,congrArg (fun z : ℝ => z * scale p) he]

/-- Uniform finite bounds on the actual terminal cost series. -/
theorem finite_cost (hn : 0 < Fintype.card I) (hp : Models p A)
    {L : ℕ} (h : Crossing p L) (n : ℕ) :
    (∑ k ∈ Finset.range n, TerminalIterationCost A (samples I) (L+k)) ≤
      (9/2 * RetryReach A (samples I) L) / scale p := by
  have he := flow hn hp L n
  rw [prefix_eq hn hp h.2,actual_eq hn hp] at he
  rw [le_div_iff₀ (scale_pos p)]
  linarith only [he,mul_lt_mul_of_pos_left (aggregate h n).2 (reached hn hp L)]

/-- No bounded support assumption is needed to remove the cutoff. -/
theorem tail_cost (hn : 0 < Fintype.card I) (hp : Models p A)
    {L : ℕ} (h : Crossing p L) :
    ∃ q : ℝ, HasSum (fun k => TerminalIterationCost A (samples I) (L+k)) q ∧
      q / RetryReach A (samples I) L ≤ 9/2 * (1/scale p) := by
  have hz (k : ℕ) : 0 ≤ TerminalIterationCost A (samples I) (L+k) :=
    terminal_nonneg hn A _
  have hs := summable_of_sum_range_le hz (finite_cost hn hp h)
  refine ⟨_,hs.hasSum,?_⟩
  rw [div_le_iff₀ (reached hn hp _),← mul_div_assoc,mul_one,div_mul_eq_mul_div]
  exact hs.tsum_le_of_sum_range_le (finite_cost hn hp h)

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
