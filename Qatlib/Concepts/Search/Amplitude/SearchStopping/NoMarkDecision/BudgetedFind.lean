/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.SearchStopping.NoMarkDecision.VerifiedWindow
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Budgeted Boolean search with fresh retries

Each fresh attempt uses the same width determined by the finite address space. Reserve a fixed
number of attempts at their maximum cost before searching, and stop at the first verified
address. The finite product law uses independent potential attempts to describe the execution.
Only the prefix actually traversed contributes to the query receipt. A timeout is a negative
decision and is a false negative precisely when the oracle has a mark.
-/

@[expose] public section

open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open scoped BigOperators

namespace Qatlib.Concepts.SearchStopping.NoMarkDecision

variable {I : Type*}

/-- Read trial outcomes in order, returning the first verified address and the sum of the
query costs through that trial. If every trial rejects, return `none` and the entire cost. -/
def runTrials {m : ℕ} : {n : ℕ} → (Fin n → Fin m × Option I) → Option I × ℕ
  | 0, _ => (none, 0)
  | n + 1, trials =>
    let cost := (trials 0).1.val + 1
    match (trials 0).2 with
    | some i => (some i, cost)
    | none =>
      let rest := runTrials (n := n) (fun k => trials k.succ)
      (rest.1, cost + rest.2)

/-- Every trajectory, including rejection on all attempts, respects the reserved query budget. -/
theorem run_trials_cost_le {m n : ℕ} (trials : Fin n → Fin m × Option I) :
    (runTrials trials).2 ≤ n * m := by
  induction n with
  | zero => simp [runTrials]
  | succ n ih =>
    have hhead : (trials 0).1.val + 1 ≤ m := (trials 0).1.isLt
    have htail := ih (fun k : Fin n => trials k.succ)
    cases h : (trials 0).2 <;> simp only [runTrials, h, Nat.succ_mul] <;> omega

/-- The run times out exactly when every potential attempt rejects. -/
theorem run_trials_none_iff {m n : ℕ} (trials : Fin n → Fin m × Option I) :
    (runTrials trials).1 = none ↔ ∀ k, (trials k).2 = none := by
  induction n with
  | zero => simp [runTrials]
  | succ n ih =>
    rw [Fin.forall_fin_succ]
    cases h : (trials 0).2 with
    | none => simp [runTrials, h, ih]
    | some i => simp [runTrials, h]

/-- A returned address occurs as a verified output of one of the trials. -/
theorem run_trials_some {m n : ℕ} (trials : Fin n → Fin m × Option I) (i : I)
    (h : (runTrials trials).1 = some i) : ∃ k, (trials k).2 = some i := by
  induction n with
  | zero => simp [runTrials] at h
  | succ n ih =>
    cases hfirst : (trials 0).2 with
    | none =>
      have htail : (runTrials (fun k : Fin n => trials k.succ)).1 = some i := by
        simpa [runTrials, hfirst] using h
      obtain ⟨k, hk⟩ := ih _ htail
      exact ⟨k.succ, hk⟩
    | some a =>
      exact ⟨0, by simpa [runTrials, hfirst] using h⟩

variable [Fintype I]

/-- Number of complete windows that can be reserved against a Boolean-query budget. -/
def budgetTrials (I : Type*) [Fintype I] (budget : ℕ) : ℕ :=
  budget / windowWidth (Fintype.card I)

/-- The query receipt of every budgeted execution is at most the supplied budget. -/
theorem budget_trials_cost_le (budget : ℕ)
    (trials : Fin (budgetTrials I budget) → Fin (windowWidth (Fintype.card I)) × Option I) :
    (runTrials trials).2 ≤ budget :=
  (run_trials_cost_le trials).trans (Nat.div_mul_le_self _ _)

variable [DecidableEq I]

/-- The probability of an event on the optional address and the actual query receipt, obtained
by pushing the independent window law through the early stopping execution. -/
noncomputable def findEventMass (f : I → Bool) (budget : ℕ)
    (event : Option I × ℕ → Prop) : ℝ := by
  classical
  let m := windowWidth (Fintype.card I)
  exact ∑ trials : Fin (budgetTrials I budget) → Fin m × Option I,
    if event (runTrials trials) then ∏ k, verifiedTrialMass f m (trials k) else 0

/-- The budgeted execution has nonnegative event masses and total mass one. -/
theorem find_event_law (hI : 0 < Fintype.card I) (f : I → Bool) (budget : ℕ) :
    (∀ event, 0 ≤ findEventMass f budget event) ∧
      findEventMass f budget (fun _ => True) = 1 := by
  classical
  let m := windowWidth (Fintype.card I)
  have hm : 0 < m := Nat.succ_pos _
  have h := search_joint_attempt_law hI (markedSupport f) m hm
  constructor
  · intro event
    unfold findEventMass
    apply Finset.sum_nonneg
    intro trials _
    split_ifs
    · exact Finset.prod_nonneg (fun k _ => h.1 (trials k))
    · exact le_rfl
  · unfold findEventMass
    simp only [ite_true]
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
    simp [verifiedTrialMass]
    change (∑ j : Fin m × Option I, AttemptMass (markedSupport f) m j) ^
      budgetTrials I budget = 1
    rw [h.2.1, one_pow]

/-- There is zero probability of returning a particular unmarked address, at any query cost. -/
theorem find_unmarked_mass_zero (hI : 0 < Fintype.card I) (f : I → Bool) (budget : ℕ)
    (i : I) (hi : f i = false) : findEventMass f budget (fun r => r.1 = some i) = 0 := by
  classical
  unfold findEventMass
  apply Finset.sum_eq_zero
  intro trials _
  by_cases hout : (runTrials trials).1 = some i
  · rw [ite_eq_left hout]
    obtain ⟨k, hk⟩ := run_trials_some trials i hout
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    have hz := (search_joint_attempt_law hI (markedSupport f) _
      (Nat.succ_pos (Fintype.card I).sqrt)).2.2 (trials k).1 i (by simp [hi])
    change AttemptMass (markedSupport f) _ (trials k) = 0
    have heq : trials k = ((trials k).1, some i) := Prod.ext rfl hk
    rw [heq]
    exact hz
  · exact ite_eq_right hout

/-- No probability mass is assigned to a receipt exceeding the query allowance. -/
theorem find_over_budget_mass_zero (f : I → Bool) (budget : ℕ) :
    findEventMass f budget (fun r => budget < r.2) = 0 := by
  classical
  unfold findEventMass
  exact Finset.sum_eq_zero (fun trials _ => ite_eq_right (not_lt_of_ge
    (budget_trials_cost_le budget trials)))

/-- The probability that the existence decision is negative is exactly the single-window
rejection probability raised to the number of reserved windows. -/
theorem find_timeout_mass (f : I → Bool) (budget : ℕ) :
    findEventMass f budget (fun r => r.1 = none) =
      CheckedFailure (markedSupport f) (windowWidth (Fintype.card I)) ^ budgetTrials I budget := by
  classical
  have hs (m : ℕ) :
      (∑ x : Fin m × Option I, if x.2 = none then verifiedTrialMass f m x else 0) =
        CheckedFailure (markedSupport f) m := by
    rw [Fintype.sum_prod_type]
    simpa [Fintype.sum_option, verifiedTrialMass] using
      (search_joint_attempt_marginals (markedSupport f) m).1
  let m := windowWidth (Fintype.card I)
  let rejectWeight (x : Fin m × Option I) : ℝ :=
    if x.2 = none then verifiedTrialMass f m x else 0
  unfold findEventMass
  calc
    _ = ∑ trials : Fin (budgetTrials I budget) → Fin m × Option I,
        ∏ k, rejectWeight (trials k) := by
      apply Finset.sum_congr rfl
      intro trials _
      dsimp only [rejectWeight]
      rw [Fintype.prod_ite_zero]
      simp only [run_trials_none_iff, m]
    _ = _ := by
      rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ
        (fun _ : Fin (budgetTrials I budget) => rejectWeight)]
      simp [rejectWeight, hs, m]

/-- On an all-false oracle the negative decision occurs with probability one. -/
theorem find_empty_timeout (hI : 0 < Fintype.card I) (f : I → Bool) (budget : ℕ)
    (hempty : ∀ i, f i = false) : findEventMass f budget (fun r => r.1 = none) = 1 := by
  have hA : markedSupport f = ∅ := by ext i; simp [hempty]
  have hm : 0 < windowWidth (Fintype.card I) := Nat.succ_pos _
  rw [find_timeout_mass, hA, (search_empty_failure hI _ hm).2, one_pow]

/-- On an oracle with a marked address, the probability of a false negative is at most three
quarters to the power of the number of complete windows the budget buys. -/
theorem find_false_empty_le (hI : 0 < Fintype.card I) (f : I → Bool) (budget : ℕ)
    (hex : ∃ i, f i = true) :
    findEventMass f budget (fun r => r.1 = none) ≤ (3 / 4 : ℝ) ^ budgetTrials I budget := by
  rw [find_timeout_mass]
  exact pow_le_pow_left₀ (search_checked_random_attempt hI (markedSupport f)
    _ (Nat.succ_pos _)).2.2.1.2 (window_rejection_le hI f hex) _

/-- Finding an address and timing out partition the unit mass of the budgeted experiment. -/
theorem find_success_add_timeout (hI : 0 < Fintype.card I) (f : I → Bool) (budget : ℕ) :
    findEventMass f budget (fun r => r.1.isSome = true) +
      findEventMass f budget (fun r => r.1 = none) = 1 := by
  classical
  have h := (find_event_law hI f budget).2
  unfold findEventMass at h ⊢
  rw [← Finset.sum_add_distrib, ← h]
  apply Finset.sum_congr rfl
  intro trials _
  cases hresult : (runTrials trials).1 <;> simp [hresult]

/-- Reserving one size-dependent window per repetition gives a uniform one-sided search
guarantee. The query allowance is fixed before choosing the oracle. -/
theorem uniform_budgeted_find (hI : 0 < Fintype.card I) (reps : ℕ) :
    ∃ budget : ℕ, (budget : ℝ) ≤ reps * (Real.sqrt (Fintype.card I) + 1) ∧
      ∀ f : I → Bool,
        (∀ i, f i = false → findEventMass f budget (fun r => r.1 = some i) = 0) ∧
        ((∀ i, f i = false) → findEventMass f budget (fun r => r.1 = none) = 1) ∧
        ((∃ i, f i = true) → findEventMass f budget (fun r => r.1 = none) ≤ (3 / 4 : ℝ) ^ reps) := by
  let m := windowWidth (Fintype.card I)
  refine ⟨reps * m, ?_, fun f => ⟨find_unmarked_mass_zero hI f _,
    find_empty_timeout hI f _, ?_⟩⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (window_width_bounds _).2 (Nat.cast_nonneg _)
  · intro hex
    have hn : budgetTrials I (reps * m) = reps :=
      Nat.mul_div_cancel _ (Nat.succ_pos _)
    simpa only [hn] using find_false_empty_le hI f (reps * m) hex

end Qatlib.Concepts.SearchStopping.NoMarkDecision
