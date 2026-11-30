/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SearchStopping.NoMarkDecision.BudgetedFind

/-! Ordinary-module checks for verified search, timeout, and query receipts on finite domains. -/

open Qatlib.Concepts.SearchStopping.NoMarkDecision
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Foundations.PureStateMath

namespace QatlibTests.NoMarkDecisionRegression

/-- An oracle with one marked address and one unmarked address. -/
def oneMark (i : Fin 2) : Bool := i == 0

/-- The iteration window on a two-address domain has width two. -/
private theorem window_width_fin_two : windowWidth (Fintype.card (Fin 2)) = 2 := by
  rw [windowWidth, Fintype.card_fin, Nat.sqrt_two]

example : VerifyState oneMark (0 : Fin 2) = Ket ((0 : Fin 2), true) :=
  verify_state_eq_ket oneMark 0

example : VerifyState oneMark (1 : Fin 2) = Ket ((1 : Fin 2), false) :=
  verify_state_eq_ket oneMark 1

example : findEventMass oneMark 8 (fun r => r.1 = none) < 1 / 3 := by
  have h := find_false_empty_le (by decide : 0 < Fintype.card (Fin 2))
    oneMark 8 ⟨0, rfl⟩
  have hn : budgetTrials (Fin 2) 8 = 4 := by
    rw [budgetTrials, window_width_fin_two]
  rw [hn] at h
  exact h.trans_lt (by norm_num)

example : findEventMass oneMark 8 (fun r => r.1 = some 1) = 0 :=
  find_unmarked_mass_zero (by decide) oneMark 8 1 rfl

example : 2 / 3 < findEventMass oneMark 8 (fun r => r.1.isSome = true) := by
  have hcard : 0 < Fintype.card (Fin 2) := by decide
  have htail := find_false_empty_le hcard oneMark 8 ⟨0, rfl⟩
  have hn : budgetTrials (Fin 2) 8 = 4 := by
    rw [budgetTrials, window_width_fin_two]
  rw [hn] at htail
  linarith [find_success_add_timeout hcard oneMark 8]

example : findEventMass (fun _ : Fin 4 => false) 8 (fun r => r.1 = none) = 1 :=
  find_empty_timeout (by decide) _ 8 (fun _ => rfl)

example : findEventMass oneMark 8 (fun r => 8 < r.2) = 0 :=
  find_over_budget_mass_zero oneMark 8

example :
    runTrials (![ ((1 : Fin 2), (none : Option (Fin 2))), (0, some 0), (1, some 0) ]) =
      (some (0 : Fin 2), 3) := rfl

example :
    runTrials (![ ((1 : Fin 2), (none : Option (Fin 2))), (0, none), (1, none) ]) =
      ((none : Option (Fin 2)), 5) := rfl

example : 0 < findEventMass oneMark 2 (fun r => r.1 = none) := by
  have hcard : 0 < Fintype.card (Fin 2) := by decide
  have hn : budgetTrials (Fin 2) 2 = 1 := by
    rw [budgetTrials, window_width_fin_two]
  rw [find_timeout_mass, window_width_fin_two, hn, pow_one]
  have hsupport : markedSupport oneMark = {0} := by decide
  have hz : CheckedRejectMass (markedSupport oneMark) 0 = 1 / 2 := by
    rw [(search_checked_attempt hcard _ _).2.2.1, hsupport]
    change 1 - MeasureProb (Uniform (Fin 2)) {0} = _
    norm_num [MeasureProb, search_uniform_born]
  have hs := (search_joint_attempt_marginals (markedSupport oneMark) 2).1
  rw [← hs, Fin.sum_univ_two]
  change 0 < CheckedRejectMass (markedSupport oneMark) 0 / 2 + _
  rw [hz]
  have hnonneg := (search_joint_attempt_law hcard (markedSupport oneMark) 2 (by decide)).1
    ((1 : Fin 2), none)
  linarith

#print axioms verify_state_eq_ket
#print axioms verified_trial_mass_eq_born
#print axioms verified_trial_queries
#print axioms find_event_law
#print axioms find_timeout_mass
#print axioms find_over_budget_mass_zero
#print axioms find_success_add_timeout
#print axioms uniform_budgeted_find

end QatlibTests.NoMarkDecisionRegression
