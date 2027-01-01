/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Flow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conditioning the full terminal distribution on reaching a given stage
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
open Finset

/-- Joint terminal mass of a successful output and reaching stage L.
The terminal stage index is zero-based, as in the source schedule. -/
def retained (A : Finset I) (L : ℕ) (x : TerminalTrace I (samples I)) :=
  if L ≤ x.1 then TerminalMass A (samples I) x else 0

/-- Conditional distribution on the original terminal traces. -/
def conditional (A : Finset I) (L : ℕ) (x : TerminalTrace I (samples I)) :=
  retained A L x / RetryReach A (samples I) L

private theorem lift_rows {f : ℕ → ℝ} {q : ℝ} {L : ℕ}
    (h : HasSum (fun k => f (L+k)) q) :
    HasSum (fun n => if L ≤ n then f n else 0) q := by
  rw [← hasSum_nat_add_iff' L]
  have he : (∑ j ∈ range L, if L ≤ j then f j else 0) = 0 :=
    sum_eq_zero fun j hj => ite_eq_right (not_le.mpr (mem_range.mp hj))
  rw [he,sub_zero]
  simpa only [Nat.le_add_left,Nat.le_add_right,ite_true,Nat.add_comm] using h

theorem retained_pos (hn : 0 < Fintype.card I) (A : Finset I)
    (L : ℕ) (x : TerminalTrace I (samples I)) : 0 ≤ retained A L x := by
  unfold retained
  split
  · exact ((search_terminal_stage_law hn A _ (samples_pos hn) x.1).1 x.2).1
  exact le_rfl

/-- The total probability of the event used in conditioning equals
the product of the preceding rejection probabilities. -/
theorem retained_sum (ha : 0 < A.card) (hb : A.card < Fintype.card I) (L : ℕ) :
    HasSum (retained A L) (RetryReach A (samples I) L) := by
  have hn := ha.trans hb
  have he := search_source_all_density_termination (6/5) (by norm_num) (by norm_num) A ha hb
  have hh : HasSum (fun k => RetryFirstSuccess A (samples I) (L+k))
      (RetryReach A (samples I) L) := by
    have ht : 1 - ∑ j ∈ range L, RetryFirstSuccess A (samples I) j =
        RetryReach A (samples I) L := by
      linarith only [(search_retry_prefix hn A _ (samples_pos hn) L).2.2.1]
    rw [← ht]
    simpa only [Nat.add_comm,samples] using (hasSum_nat_add_iff' L).mpr he
  apply search_nonnegative_trace_sum _ (retained_pos hn A L)
  convert lift_rows (f := RetryFirstSuccess A (samples I)) hh using 1
  funext n
  by_cases h : L ≤ n
  · simpa only [retained,h,ite_true,TerminalMass] using
      (search_terminal_stage_law hn A _ (samples_pos hn) n).2
  simp [retained,h]

/-- Cost-weighted mass on the same event, including the entire prefix
even when that prefix contains no successful outcomes. -/
theorem retained_cost (hn : 0 < Fintype.card I) {L : ℕ} {q : ℝ}
    (he : HasSum (fun k => TerminalIterationCost A (samples I) (L+k)) q) :
    HasSum (fun x => retained A L x * (TerminalCost (samples I) x : ℝ)) q := by
  apply search_nonnegative_trace_sum
  · exact fun x => mul_nonneg (retained_pos hn A L x) (by positivity)
  convert lift_rows (f := TerminalIterationCost A (samples I)) he using 1
  funext n
  by_cases h : L ≤ n
  · simp only [retained,h,ite_true]
    rfl
  simp [retained,h]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
