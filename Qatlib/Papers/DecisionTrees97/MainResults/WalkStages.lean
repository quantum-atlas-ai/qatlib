/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveInfo.ClassicalDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Last departure and terminal query bounds for decision trees

The last visit to the root partitions successful finite walks, a discrete
version of the decomposition in [FarhiGutmann1998], Section II, Eq. (2.15)
([preprint](https://arxiv.org/abs/quant-ph/9706062v2)).
For an oracle with a unique terminal mark, a query tree can distinguish a
mark from the unmarked oracle only if its unmarked trace visits the mark.
Splitting this trace gives a lower bound on the expected terminal query
budget after charging the distinct addresses in the prefix.
-/

@[expose] public section

namespace Qatlib.Papers.DecisionTrees97.MainResults.WalkStages

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs
open scoped BigOperators

/-- Root visit times up to and including a finite horizon. -/
def rootVisitTimes {V : Type*} [DecidableEq V] (path : ℕ → V) (root : V) (T : ℕ) :
    Finset ℕ := (Finset.range (T + 1)).filter fun t => path t = root

/-- The last root visit exists for every path started at the root. -/
def lastRootTime {V : Type*} [DecidableEq V] (path : ℕ → V) (root : V) (T : ℕ)
    (hstart : path 0 = root) : ℕ :=
  (rootVisitTimes path root T).max' ⟨0, by simp [rootVisitTimes, hstart]⟩

/-- The chosen time is a root visit, and the remaining suffix has no root visit. -/
theorem lastRootTime_spec {V : Type*} [DecidableEq V] (path : ℕ → V) (root : V) (T : ℕ)
    (hstart : path 0 = root) :
    let last := lastRootTime path root T hstart
    last ≤ T ∧ path last = root ∧ ∀ t, last < t → t ≤ T → path t ≠ root := by
  dsimp only
  let last := lastRootTime path root T hstart
  have hm : last ∈ rootVisitTimes path root T := Finset.max'_mem _ _
  have hp := Finset.mem_filter.mp hm
  refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hp.1), hp.2, ?_⟩
  intro t hlt hle hroot
  have hvisit : t ∈ rootVisitTimes path root T :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hroot⟩
  exact (not_le_of_gt hlt) (Finset.le_max' _ t hvisit)

/-- The mass of terminal hits with a prescribed last departure time. -/
noncomputable def phaseHitMass {Ω V : Type*} [Fintype Ω] [DecidableEq V]
    (path : Ω → ℕ → V) (w : Ω → ℝ) (root target : V) (T k : ℕ)
    (hstart : ∀ seed, path seed 0 = root) : ℝ :=
  ∑ seed, if path seed T = target ∧ lastRootTime (path seed) root T (hstart seed) = k then
    w seed else 0

/-- Summing the disjoint departure phases gives the terminal hit mass of the finite walk law. -/
theorem sum_phaseHitMass {Ω V : Type*} [Fintype Ω] [DecidableEq V]
    (path : Ω → ℕ → V) (w : Ω → ℝ) (root target : V) (T : ℕ)
    (hstart : ∀ seed, path seed 0 = root) (hne : root ≠ target) :
    (∑ k ∈ Finset.range T, phaseHitMass path w root target T k hstart) =
      ∑ seed, if path seed T = target then w seed else 0 := by
  unfold phaseHitMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro seed _
  by_cases hhit : path seed T = target
  · obtain ⟨hbound, hvem, _⟩ := lastRootTime_spec (path seed) root T (hstart seed)
    have hlast : lastRootTime (path seed) root T (hstart seed) ≠ T := by
      intro h
      rw [h, hhit] at hvem
      exact hne hvem.symm
    have hmem := Finset.mem_range.mpr (lt_of_le_of_ne hbound hlast)
    simp [hhit, hmem]
  · simp [hhit]

/-- The sequence of query addresses visited in a run of an adaptive tree. -/
def queryTrace {I : Type} (oracle : I → Bool) : QueryTree I Bool Bool → List I
  | .leaf _ => []
  | .ask q next => q :: queryTrace oracle (next (oracle q))

/-- The trace length equals the actual query count returned by the tree evaluator. -/
theorem queryTrace_length {I : Type} (oracle : I → Bool) (tree : QueryTree I Bool Bool) :
    (queryTrace oracle tree).length = (run oracle tree).2 := by
  induction tree with
  | leaf y => rfl
  | ask q next ih => simp [queryTrace, run, ih (oracle q)]

/-- The terminal oracle recognizing exactly one marked address. -/
def oneMark {I : Type} [DecidableEq I] (mark q : I) : Bool := decide (q = mark)

/-- A mark absent from the unmarked trace leaves both the output and query count unchanged. -/
theorem run_eq_unmarked_of_not_mem {I : Type} [DecidableEq I] (mark : I)
    (tree : QueryTree I Bool Bool) (h : mark ∉ queryTrace (fun _ => false) tree) :
    run (oneMark mark) tree = run (fun _ => false) tree := by
  induction tree with
  | leaf y => rfl
  | ask q next ih =>
    have hq : q ≠ mark := by
      intro he
      exact h (by simp [queryTrace, he])
    have hs : mark ∉ queryTrace (fun _ => false) (next false) := by
      intro hm
      exact h (by simp [queryTrace, hm])
    have ha : oneMark mark q = false := by simp [oneMark, hq]
    simp only [run, ha]
    rw [ih false hs]

/-- The marks for which an adaptive terminal oracle changes the decision. -/
def distinguishingMarks {I : Type} [Fintype I] [DecidableEq I] (tree : QueryTree I Bool Bool) :
    Finset I := Finset.univ.filter fun mark =>
  (run (oneMark mark) tree).1 ≠ (run (fun _ => false) tree).1

/-- A cut in the unmarked trace charges the two phases by their distinct queried addresses. -/
theorem distinguishing_card_le_phase_cards {I : Type} [Fintype I] [DecidableEq I]
    (tree : QueryTree I Bool Bool) (cut : ℕ) :
    let trace := queryTrace (fun _ => false) tree
    (distinguishingMarks tree).card ≤
      (trace.take cut).toFinset.card + (trace.drop cut).toFinset.card := by
  dsimp only
  let trace := queryTrace (fun _ => false) tree
  have hsubset : distinguishingMarks tree ⊆
      (trace.take cut).toFinset ∪ (trace.drop cut).toFinset := by
    intro mark hm
    have hchanges := (Finset.mem_filter.mp hm).2
    have hmem : mark ∈ trace := by
      by_contra hnot
      exact hchanges (congrArg Prod.fst (run_eq_unmarked_of_not_mem mark tree hnot))
    simpa only [Finset.mem_union, List.mem_toFinset, ← List.mem_append, List.take_append_drop]
      using hmem
  exact (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)

/-- The uniform-mark disagreement probability for a finite distribution of adaptive trees. -/
noncomputable def averageDisagreement {Ω : Type*} {I : Type} [Fintype Ω] [Fintype I]
    [DecidableEq I] (w : Ω → ℝ) (tree : Ω → QueryTree I Bool Bool) : ℝ :=
  (∑ seed, w seed * ((distinguishingMarks (tree seed)).card : ℝ)) / (Fintype.card I : ℝ)

/-- The uniform-mark advantage times the address-space cardinality is at most the charged
prefix addresses plus the actual suffix queries, averaged over the random seed. -/
theorem average_disagreement_query_lower {Ω : Type*} {I : Type}
    [Fintype Ω] [Fintype I] [Nonempty I] [DecidableEq I]
    (w : Ω → ℝ) (tree : Ω → QueryTree I Bool Bool) (cut : Ω → ℕ)
    (hw : ∀ seed, 0 ≤ w seed) {advantage : ℝ}
    (hadv : advantage ≤ averageDisagreement w tree) :
    advantage * (Fintype.card I : ℝ) ≤
      ∑ seed, w seed *
        (let trace := queryTrace (fun _ => false) (tree seed)
         ((trace.take (cut seed)).toFinset.card : ℝ) + ((trace.drop (cut seed)).length : ℝ)) := by
  have hc : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply ((le_div_iff₀ hc).mp hadv).trans
  apply Finset.sum_le_sum
  intro seed _
  apply mul_le_mul_of_nonneg_left _ (hw seed)
  dsimp only
  exact_mod_cast (distinguishing_card_le_phase_cards (tree seed) (cut seed)).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _)

/-- Exact detection in the one-mark terminal model must query every address in its unmarked run. -/
theorem exact_terminal_query_lower {I : Type} [Fintype I] [DecidableEq I]
    (tree : QueryTree I Bool Bool) (hempty : (run (fun _ => false) tree).1 = false)
    (hmarked : ∀ mark, (run (oneMark mark) tree).1 = true) :
    Fintype.card I ≤ (run (fun _ => false) tree).2 := by
  have hall : distinguishingMarks tree = Finset.univ := by
    ext mark
    simp [distinguishingMarks, hempty, hmarked]
  have hcard := distinguishing_card_le_phase_cards tree 0
  rw [hall, Finset.card_univ] at hcard
  simp only [List.take_zero, List.drop_zero, List.toFinset_nil, Finset.card_empty, zero_add] at hcard
  rw [← queryTrace_length]
  exact hcard.trans (List.toFinset_card_le _)

/-- For depth-`n` binary leaves, the terminal-only exact query lower bound is `2^n`. -/
theorem binary_leaf_query_lower (n : ℕ) [DecidableEq (Fin n → Bool)]
    (tree : QueryTree (Fin n → Bool) Bool Bool)
    (hempty : (run (fun _ => false) tree).1 = false)
    (hmarked : ∀ mark, (run (oneMark mark) tree).1 = true) :
    2 ^ n ≤ (run (fun _ => false) tree).2 := by
  simpa using exact_terminal_query_lower tree hempty hmarked

/-- Resolve the queries whose answers are public and retain the adaptive terminal queries. -/
def terminalTree {J I : Type} (known : J → Bool) :
    QueryTree (Sum J I) Bool Bool → QueryTree I Bool Bool
  | .leaf y => .leaf y
  | .ask (.inl q) next => terminalTree known (next (known q))
  | .ask (.inr q) next => .ask q fun a => terminalTree known (next a)

/-- Fixing the public answers preserves decisions and uses no more queries. -/
theorem terminalTree_simulates {J I : Type} (known : J → Bool) (terminal : I → Bool)
    (tree : QueryTree (Sum J I) Bool Bool) :
    (run terminal (terminalTree known tree)).1 = (run (Sum.elim known terminal) tree).1 ∧
      (run terminal (terminalTree known tree)).2 ≤ (run (Sum.elim known terminal) tree).2 := by
  induction tree with
  | leaf y => simp [terminalTree, run]
  | ask q next ih =>
    cases q with
    | inl j =>
      have h := ih (known j)
      exact ⟨by simpa [terminalTree, run] using h.1,
        by simpa [terminalTree, run] using h.2.trans (Nat.le_succ _)⟩
    | inr i =>
      have h := ih (terminal i)
      exact ⟨by simpa [terminalTree, run] using h.1,
        by simpa [terminalTree, run] using Nat.add_le_add_right h.2 1⟩

/-- The exact terminal lower bound lifts through arbitrary public queries whose answers
are shared by the marked and unmarked cases. -/
theorem exact_query_lower_with_public_answers {J I : Type} [Fintype I] [DecidableEq I]
    (known : J → Bool) (tree : QueryTree (Sum J I) Bool Bool)
    (hempty : (run (Sum.elim known (fun _ => false)) tree).1 = false)
    (hmarked : ∀ mark, (run (Sum.elim known (oneMark mark)) tree).1 = true) :
    Fintype.card I ≤ (run (Sum.elim known (fun _ => false)) tree).2 := by
  have hnull := terminalTree_simulates known (fun _ => false) tree
  have hpos (mark : I) := terminalTree_simulates known (oneMark mark) tree
  exact (exact_terminal_query_lower (terminalTree known tree) (hnull.1.trans hempty)
    (fun mark => (hpos mark).1.trans (hmarked mark))).trans hnull.2

end Qatlib.Papers.DecisionTrees97.MainResults.WalkStages
