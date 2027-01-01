/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Splitting the first-visit calculation at an actual checkpoint

The law used for the second part is advanced without absorbing visits.
Counting only new hits after the split avoids charging an optimum that is
already present under the Gibbs law, especially at the frozen endpoint.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Evolve a state law through every scheduled proposal, with no stopping. -/
def reach (p : State n → ℝ) (l : List (Trial n)) :=
  l.foldl (fun q c => push c q) p

/-- Distribution reached from the prescribed uniform input. -/
def checkpoint (l : List (Trial n)) := reach (start n) l

/-- The actual forward law stays nonnegative. -/
theorem reach_nonneg (l : List (Trial n)) {p : State n → ℝ} (hp : ∀ z, 0 ≤ p z) :
    ∀ z, 0 ≤ reach p l z := by
  induction l generalizing p with
  | nil => exact hp
  | cons c l ih => exact ih (push_nonneg c hp)

/-- Forward evolution has no loss of probability. -/
theorem reach_total (l : List (Trial n)) (p : State n → ℝ) :
    ∑ z, reach p l z = ∑ z, p z := by
  induction l generalizing p with
  | nil => rfl
  | cons c l ih =>
    change ∑ z, reach (push c p) l z = _
    rw [ih,push_total]

/-- The distribution at the checkpoint has total mass one. -/
theorem checkpoint_total (l : List (Trial n)) : ∑ z, checkpoint l z = 1 :=
  (reach_total _ _).trans (start_total _)

/-- Probability of a first visit occurring strictly after a prefix. -/
def extra (l r : List (Trial n)) (z : State n) :=
  hit (step energy proposal) goal (l ++ r) z - hit (step energy proposal) goal l z

/-- A first visit at the current state leaves no later first visit. -/
theorem extra_step (c : Trial n) (l r : List (Trial n)) (z : State n) :
    extra (c::l) r z = if goal z then 0 else step energy proposal c (extra l r) z := by
  simp only [extra,List.cons_append,hit]
  split
  · exact sub_self _
  · simp only [step,propose,extra]
    ring

/-- The zero-length prefix gives an ordinary bounded payoff. -/
theorem extra_bounds (r : List (Trial n)) (z : State n) :
    extra [] r z ∈ Set.Icc (0:ℝ) 1 := by
  rw [extra,List.nil_append,hit]
  have hh := hit_bounds (step_bounded energy proposal) goal r z
  by_cases h : goal z
  · have he : hit (step energy proposal) goal r z = 1 := by
      cases r <;> rw [hit,ite_eq_left h]
    simp [he,h]
  · simpa [h] using hh

/-- Adding a suffix can only increase the first-visit probability. -/
theorem extra_nonneg (l r : List (Trial n)) (z : State n) : 0 ≤ extra l r z := by
  induction l generalizing z with
  | nil => exact (extra_bounds _ _).1
  | cons c l ih =>
    rw [extra_step]
    split
    · exact le_rfl
    · exact propose_nonneg _ _ _ _ ih

/-- Ignoring earlier visits when propagating the input law can only
increase the contribution from strict first visits after the split. -/
theorem extra_le (l r : List (Trial n)) {p : State n → ℝ} (hp : ∀ z, 0 ≤ p z) :
    value p (extra l r) ≤ value (reach p l) (extra [] r) := by
  induction l generalizing p with
  | nil => exact le_rfl
  | cons c l ih =>
    have h (z : State n) : extra (c::l) r z ≤ step energy proposal c (extra l r) z := by
      rw [extra_step]
      split
      · exact propose_nonneg _ _ _ _ (extra_nonneg _ _)
      · exact le_rfl
    refine (value_mono hp h).trans ?_
    rw [adjoint]
    exact ih (push_nonneg c hp)

/-- Full visit probability is bounded by visits up to the split and
new visits from the true, unabsorbed law of the chain at that time. -/
theorem split_bound (l r : List (Trial n)) :
    initial (l ++ r) ≤ initial l + value (checkpoint l) (extra [] r) := by
  have h : value (start n) (extra l r) = initial (l++r) - initial l := by
    simp only [value,extra,mul_sub,sum_sub_distrib,start,initial_eq,success,Prod.mk.eta]
  refine sub_le_iff_le_add'.mp ?_
  rw [← h]
  exact extra_le _ _ start_nonneg

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
