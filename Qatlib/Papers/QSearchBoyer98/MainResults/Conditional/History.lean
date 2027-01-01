/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Attempt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exactly reweighting the prefix on histories that reach the crossing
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

theorem reached (hn : 0 < Fintype.card I) (hp : Models p A) (i : ℕ) :
    0 < RetryReach A (samples I) i :=
  Finset.prod_pos (fun j _ => failure_pos hn hp j)

theorem recur (A : Finset I) (i : ℕ) :
    RetryReach A (samples I) (i+1) = RetryReach A (samples I) i *
      CheckedFailure A (samples I i) := by
  rw [RetryReach,Finset.prod_range_succ,RetryReach]

/-- When extending a history by a failed trial, the old accumulated
charge is discounted by the new failure probability. The new charge
is weighted by the mass reaching the old history. -/
theorem live (hn : 0 < Fintype.card I) (A : Finset I) (i : ℕ) :
    let m := samples I
    LiveIterationCost A m (i+1) =
      LiveIterationCost A m i * CheckedFailure A (m i) +
      RetryReach A m i * ∑ j : Fin (m i), AttemptMass A (m i) (j,none) * (j.val:ℝ) := by
  dsimp only
  rw [search_live_cost_step,LiveIterationCost,
    ← (search_joint_attempt_marginals A (samples I i)).1,
    ← (search_failure_history_law hn A (samples I) (samples_pos hn) i).2,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Conditional expectation at the critical stage from the full prefix
distribution, retaining each of the actual failed iteration choices. -/
theorem prefix_eq (hn : 0 < Fintype.card I) (hp : Models p A) {L : ℕ}
    (h : ∀ i : ℕ, i < L → nominal p i < 1) :
    scale p * LiveIterationCost A (samples I) L =
      RetryReach A (samples I) L * past p L := by
  induction L with
  | zero => simp [LiveIterationCost,HistoryIterations,past]
  | succ L ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := rejected_charge hn hp L
    rw [actual_eq hn hp,min_eq_left ((h L (by omega)).le.trans p.capped)] at h₂
    have he : past p (L+1) = past p L+sunk p (nominal p L) := by
      rw [past,Finset.sum_range_succ,past]
    rw [live hn A L,recur,he]
    linarith only [congrArg (fun z : ℝ => z * CheckedFailure A (samples I L)) h₁,
      congrArg (fun z : ℝ => z * RetryReach A (samples I) L) h₂]

theorem prefix_conditional (hn : 0 < Fintype.card I) (hp : Models p A)
    {L : ℕ} (h : Crossing p L) :
    LiveIterationCost A (samples I) L / RetryReach A (samples I) L <
      3 * (1/scale p) := by
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (reached hn hp _) (scale_pos p)]
  linarith only [prefix_eq hn hp h.2,
    mul_lt_mul_of_pos_left (aggregate h 0).1 (reached hn hp L)]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
