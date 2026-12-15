/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveInfo.ClassicalDefs
import Mathlib.Tactic

/-!
# A simulator for queries to related states

[Hastings2021AdiabNoSign], §2.1, Lemma 1, replaces a query to an undiscovered
basis state by the same fixed answer R, without calling the original oracle.
Only the initial state and neighbors returned by earlier calls may be forwarded.
Discovering a previously guessed padding state aborts the simulation. Query
budgets apply pathwise for every random seed; success uses a separate coupling.
-/

@[expose] public section

namespace Qatlib.Papers.AdiabNoSign20.MainResults.RelatedQueries

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs

variable {V S A Y : Type} [DecidableEq V]

/-- Each query includes a basis state and an independently chosen path parameter. -/
abbrev Tree (V S A Y : Type) := QueryTree (V × S) A Y

/-- Compile the adaptive program using its discovered vertices and its earlier
padding guesses. A real query is issued only on the already discovered vertices.
The parameter and the original row answer are passed through unchanged. -/
def restrictTree (neighbors : A → Finset V) (fixed : A) (fallback : Y) :
    Tree V S A Y → Finset V → Finset V → Tree V S A Y
  | .leaf y, _, _ => .leaf y
  | .ask q next, known, guesses =>
      if q.1 ∈ known then
        .ask q fun a => if Disjoint (neighbors a) guesses then
          restrictTree neighbors fixed fallback (next a) (known ∪ neighbors a) guesses
          else .leaf fallback
      else restrictTree neighbors fixed fallback (next fixed) known (insert q.1 guesses)

/-- Every possible branch of a query tree takes at most q queries. This version
also permits continuous matrix elements in the answer alphabet. -/
def Within : ℕ → Tree V S A Y → Prop
  | _, .leaf _ => True
  | 0, .ask _ _ => False
  | n+1, .ask _ next => ∀ a, Within n (next a)

omit [DecidableEq V] in
private theorem within_succ {n : ℕ} (t : Tree V S A Y) (h : Within n t) : Within (n+1) t := by
  induction n generalizing t with
  | zero => cases t <;> simp_all [Within]
  | succ n ih =>
    cases t with
    | leaf => trivial
    | ask _ next => exact fun a => ih (next a) (h a)

/-- Compilation preserves the original budget on every branch, including contradictory
answers on which the simulator aborts. Skipped queries consume zero original calls. -/
theorem restrict_within (neighbors : A → Finset V) (fixed : A) (fallback : Y)
    (t : Tree V S A Y) (known guesses : Finset V) (n : ℕ) (h : Within n t) :
    Within n (restrictTree neighbors fixed fallback t known guesses) := by
  induction t generalizing known guesses n with
  | leaf => trivial
  | ask q next ih =>
    cases n with
    | zero => exact h.elim
    | succ n =>
      by_cases hq : q.1 ∈ known
      · simp only [restrictTree, hq, ↓reduceIte, Within]
        intro a
        split_ifs with hd
        · exact ih a _ _ n (h a)
        · cases n <;> trivial
      · simp only [restrictTree, hq, ↓reduceIte]
        exact within_succ _ (ih fixed _ _ n (h fixed))

/-- Every forward query is to the initial basis state or to a state returned by a
previous row. This property quantifies over all possible returned answers. -/
def OnlyRelated (neighbors : A → Finset V) : Tree V S A Y → Finset V → Prop
  | .leaf _, _ => True
  | .ask q next, known => q.1 ∈ known ∧ ∀ a, OnlyRelated neighbors (next a) (known ∪ neighbors a)

/-- The compiled program asks only related states even when the original program
attempts to guess an arbitrary address. -/
theorem restrict_only_related (neighbors : A → Finset V) (fixed : A) (fallback : Y)
    (t : Tree V S A Y) (known guesses : Finset V) :
    OnlyRelated neighbors (restrictTree neighbors fixed fallback t known guesses) known := by
  induction t generalizing known guesses with
  | leaf => trivial
  | ask q next ih =>
    by_cases hq : q.1 ∈ known
    · simp only [restrictTree, hq, ↓reduceIte, OnlyRelated, true_and]
      intro a
      split_ifs with hd
      · exact ih a _ _
      · trivial
    · simp only [restrictTree, hq, ↓reduceIte]
      exact ih fixed _ _

omit [DecidableEq V] in
private theorem run_within (oracle : V × S → A) (t : Tree V S A Y) (n : ℕ) (h : Within n t) :
    (run oracle t).2 ≤ n := by
  induction t generalizing n with
  | leaf => exact Nat.zero_le _
  | ask q next ih =>
    cases n with
    | zero => exact h.elim
    | succ n => exact Nat.succ_le_succ (ih _ n (h (oracle q)))

/-- For each fixed seed, the actual source-oracle call count of the restricted algorithm
is at most the original decision-tree budget, starting with just the given initial state. -/
theorem related_query_budget (neighbors : A → Finset V) (fixed : A) (fallback : Y)
    (oracle : V × S → A) (t : Tree V S A Y) (initial : V) (n : ℕ) (h : Within n t) :
    (run oracle (restrictTree neighbors fixed fallback t {initial} ∅)).2 ≤ n ∧
      OnlyRelated neighbors (restrictTree neighbors fixed fallback t {initial} ∅) {initial} :=
  ⟨run_within _ _ _ (restrict_within _ _ _ _ _ _ _ h), restrict_only_related _ _ _ _ _ _⟩

/-- The padded transcript agrees at each forwarded query, gives R at each guessed
address, and never reveals a previous padding guess as a new neighbor. -/
def Consistent (neighbors : A → Finset V) (fixed : A) (oracle padded : V × S → A) :
    Tree V S A Y → Finset V → Finset V → Prop
  | .leaf _, _, _ => True
  | .ask q next, known, guesses =>
    if q.1 ∈ known then oracle q = padded q ∧ Disjoint (neighbors (padded q)) guesses ∧
      Consistent neighbors fixed oracle padded (next (padded q)) (known ∪ neighbors (padded q)) guesses
    else padded q = fixed ∧
      Consistent neighbors fixed oracle padded (next fixed) known (insert q.1 guesses)

/-- Under transcript consistency the simulator returns exactly the padded run's output
and its actual count is bounded by the number of queries on that same branch. -/
theorem consistent_run (neighbors : A → Finset V) (fixed : A) (fallback : Y)
    (oracle padded : V × S → A) (t : Tree V S A Y) (known guesses : Finset V)
    (h : Consistent neighbors fixed oracle padded t known guesses) :
    (run oracle (restrictTree neighbors fixed fallback t known guesses)).1 = (run padded t).1 ∧
    (run oracle (restrictTree neighbors fixed fallback t known guesses)).2 ≤ (run padded t).2 := by
  induction t generalizing known guesses with
  | leaf => exact ⟨rfl,le_rfl⟩
  | ask q next ih =>
    by_cases hq : q.1 ∈ known
    · simp only [Consistent, hq, ↓reduceIte] at h
      obtain ⟨ha,hd,hnext⟩ := h
      simp only [restrictTree, hq, ↓reduceIte, run, ha, hd, Nat.add_le_add_iff_right]
      exact ih _ _ _ hnext
    · simp only [Consistent, hq, ↓reduceIte] at h
      simp only [restrictTree, hq, ↓reduceIte, run, h.1]
      have hs := ih fixed _ _ h.2
      exact ⟨hs.1, hs.2.trans (Nat.le_succ _)⟩

end Qatlib.Papers.AdiabNoSign20.MainResults.RelatedQueries
