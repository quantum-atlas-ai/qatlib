/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.StoppedQueryCompilation

/-!
# Consumer checks for finite adaptive compilation

The tree can reject without a query. On its other branch it reads the input bit and accepts
exactly when the returned bit is true. Both the early stop and the paid continuation have
normalized basis-state witnesses.
-/

open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryComplexity.DegreeMethod (BoolQueryTree)
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery

namespace QatlibTests.ObservedMacroCompilationRegression

set_option warningAsError true

private abbrev Register := (Fin 1 × Bool) × Unit

/-- Read the answer register into a two-outcome partition. -/
private def answerLabel (i : Register) : Fin 2 := if i.1.2 then 1 else 0

/-- Query only on the branch with a blank answer register. -/
private def reader : ObservedCircuit Register :=
  .measure 2 answerLabel (fun o => if o = 0 then
    .step .query (.measure 2 answerLabel (fun b => .halt (b == 1)))
    else .halt false)

/-- Both partitions have well-formed continuations. -/
private theorem reader_well_formed : observedWellFormed reader := by
  intro o
  by_cases ho : o = 0 <;> simp [ho, observedWellFormed]

/-- The computational-basis cell for an answer bit. -/
private def answerCell (b : Bool) : Finset Register := Finset.univ.filter (fun i => i.1.2 = b)

/-- A partition leaves a basis ket in its own cell and annihilates it in the other cell. -/
private theorem collapse_answer (b c : Bool) :
    Collapse (Ket ((0, b), ()) : QState Register) (answerCell c) =
      if b = c then Ket ((0, b), ()) else 0 := by
  funext i
  rw [collapse_apply]
  by_cases hi : i = ((0, b), ())
  · subst i
    by_cases h : b = c <;> simp [answerCell, Ket, h]
  · have hk : Ket ((0, b), ()) i = 0 := ite_eq_right hi
    rw [hk]
    by_cases h : b = c
    · rw [ite_eq_left h, hk]
      simp
    · rw [ite_eq_right h]
      simp

/-- The workspace bit oracle takes the blank basis ket to the actual answer ket. -/
private theorem query_ket (x : Fin 1 → Bool) :
    ApplyGate (workspaceBitOracle x) (Ket ((0, false), ()) : QState Register) =
      Ket ((0, x 0), ()) := by
  funext ⟨⟨i, b⟩, u⟩
  fin_cases i
  cases u
  cases b <;> cases hx : x 0 <;> simp [applyGate_workspaceBitOracle, hx, Ket]

/-- Both answer kets carry unit Born mass. -/
private theorem answer_ket_mass (b : Bool) :
    branchMass (Ket ((0, b), ()) : QState Register) = 1 :=
  measureProb_univ (normalized_ket _)

/-- Zero amplitude contributes no Born mass. -/
private theorem zero_mass : branchMass (0 : QState Register) = 0 := by
  simp [MeasureProb, BornProb]

/-- A partition of the zero state still has zero amplitude on every coordinate. -/
private theorem collapse_zero (E : Finset Register) : Collapse (0 : QState Register) E = 0 := by
  funext i
  simp [collapse_apply]

/-- The actual paid continuation reads the bit with zero error. -/
private theorem reader_acceptance (x : Fin 1 → Bool) :
    observedAcceptance (workspaceBitOracle x) reader (Ket ((0, false), ())) =
      if x 0 then (1 : ℝ) else 0 := by
  rw [observedAcceptance_eq_sum]
  simp [reader, observedTraces, List.ofFn_succ, answerLabel]
  change branchMass (Collapse (ApplyGate (workspaceBitOracle x)
    (Collapse (Ket ((0, false), ())) (answerCell false))) (answerCell true)) = _
  rw [collapse_answer false false, ite_eq_left rfl, query_ket, collapse_answer]
  cases (x 0)
  · exact zero_mass
  · exact answer_ket_mass true

/-- With a blank answer register, the expected charge is bounded by one paid query. -/
private theorem reader_expected_le_one (x : Fin 1 → Bool) :
    expectedObservedQueries (workspaceBitOracle x) reader (Ket ((0, false), ())) ≤ 1 := by
  have h := expectedObservedQueries_le_structural (workspaceBitOracle x)
    (workspaceBitOracle_unitary x) reader reader_well_formed
    (normalized_ket (((0 : Fin 1), false), ()))
  have hbudget : observedQueryBudget reader = 1 := by
    rw [← observedQueryDepth_eq_budget]
    rfl
  simpa [hbudget] using h

/-- The early reject and paid accept have positive weight on different normalized inputs. -/
example :
    (observedTraces (workspaceBitOracle (fun _ : Fin 1 => true)) reader
      (Ket ((0, true), ()))).map (fun t => (t.queries, branchMass t.state)) = [(1, 0), (1, 0), (0, 1)] ∧
    observedAcceptance (workspaceBitOracle (fun _ : Fin 1 => true)) reader
      (Ket ((0, false), ())) = 1 := by
  refine ⟨?_, reader_acceptance (fun _ => true)⟩
  simp [reader, observedTraces, List.ofFn_succ, answerLabel]
  let O := workspaceBitOracle (W := Unit) (fun _ : Fin 1 => true)
  let ψ : QState Register := Ket ((0, true), ())
  let v := ApplyGate O (Collapse ψ (answerCell false))
  change branchMass (Collapse v (answerCell false)) = 0 ∧
    branchMass (Collapse v (answerCell true)) = 0 ∧ branchMass (Collapse ψ (answerCell true)) = 1
  have hv : v = 0 := by
    dsimp only [v, ψ]
    rw [collapse_answer true false, ite_eq_right (Ne.symm Bool.false_ne_true)]
    exact Matrix.mulVec_zero O
  have hψ : Collapse ψ (answerCell true) = ψ := collapse_answer true true
  have hmass : branchMass ψ = 1 := answer_ket_mass true
  rw [hv, hψ, hmass]
  simp [collapse_zero, zero_mass]

/-- One common four-macro word distinguishes both inputs using a single paid query. -/
example : ∃ C : Circuit ((Fin 1 × Bool) × (Unit × Fin (observedTreeNodes reader + 1) × Bool)),
    IsUnitaryCircuit C ∧ QueryCount C = 1 ∧ GateCount C = 4 ∧
    ∀ x : Fin 1 → Bool,
      MeasureProb (Run (workspaceBitOracle x) C (deferredObservedInput (Ket ((0, false), ()))))
        (adaptiveObservedHistoryEvent reader (observedTreeNodes reader)) =
        if x 0 then (1 : ℝ) else 0 := by
  obtain ⟨C, hc, hq, hg, hread⟩ := observed_acceptance_exact_macro_cost reader reader_well_formed
  have hdepth : observedQueryDepth reader = 1 := rfl
  rw [hdepth] at hq
  refine ⟨C, hc, hq, by rw [hg, hq], fun x => (hread x _).trans (reader_acceptance x)⟩

/-- A zero-query cutoff can discard all acceptance of the one-query continuation. -/
example : observedAcceptance (workspaceBitOracle (fun _ : Fin 1 => true))
    (truncateObservedQueries reader 0) (Ket ((0, false), ())) = 0 := by
  rw [observedAcceptance_eq_sum]
  simp [reader, truncateObservedQueries, observedTraces, List.ofFn_succ]

/-- Expected-budget compilation applies to a proper promise with a positive query charge. -/
example :
    let T := truncateObservedQueries reader 1
    ∃ C : Circuit ((Fin 1 × Bool) × (Unit × Fin (observedTreeNodes T + 1) × Bool)),
      IsUnitaryCircuit C ∧ QueryCount C ≤ 1 ∧ GateCount C = 1 + 3 * QueryCount C ∧
      (1 : ℝ) / 2 ≤ MeasureProb
        (Run (workspaceBitOracle (fun _ => true)) C (deferredObservedInput (Ket ((0, false), ()))))
        (adaptiveObservedHistoryEvent T (observedTreeNodes T)) := by
  let ψ : QState Register := Ket ((0, false), ())
  obtain ⟨C, hc, hq, hg, hp⟩ := observed_expected_budget_compilation reader reader_well_formed
    ψ (fun x => x 0 = true) 1 1 (fun x _ => reader_expected_le_one x)
  have h := (hp (fun _ => true) rfl).1
  rw [reader_acceptance] at h
  exact ⟨C, hc, hq, hg, by norm_num at h ⊢; exact h⟩

/-- The same nonconstant algorithm supplies the premises of expected-budget classical simulation. -/
example : ∃ t : BoolQueryTree (Fin 1) Bool,
    (∀ x, (BoolQueryTree.Run x t).1 = x 0) ∧ t.MaxQueries ≤ 4096 * 5 ^ 6 := by
  apply (observed_expected_budget_classical reader reader_well_formed
    (Ket ((0, false), ())) (normalized_ket _) (fun x => x 0) 5 ?_ ?_).2
  · intro x
    rw [reader_acceptance, sub_self, abs_zero]
    norm_num
  · intro x
    have h : (((5 : ℕ) : ℝ) + 1) / 6 = 1 := by norm_num
    rw [h]
    exact reader_expected_le_one x

/-- Reading a single bit gives a normalized parity algorithm to which the stopped bound applies. -/
example : (1 : ℕ) ≤ 2 * 5 := by
  apply observed_expected_budget_parity (by decide) reader reader_well_formed
    (Ket ((0, false), ())) (normalized_ket _) 5
  · intro x
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext i
      fin_cases i
      simp
    have hfilter : ({i ∈ ({0} : Finset (Fin 1)) | x i = true} : Finset (Fin 1)) =
        if x 0 = true then {0} else ∅ := by
      ext i
      fin_cases i
      by_cases hx : x 0 = true <;> simp [hx]
    rw [reader_acceptance, huniv, hfilter]
    cases (x 0) <;> norm_num
  · intro x
    have h : (((5 : ℕ) : ℝ) + 1) / 6 = 1 := by norm_num
    rw [h]
    exact reader_expected_le_one x

#print axioms observed_full_history_exact_macro_cost
#print axioms observed_acceptance_exact_macro_cost
#print axioms observed_expected_budget_compilation
#print axioms observed_expected_budget_classical
#print axioms observed_expected_budget_parity

end QatlibTests.ObservedMacroCompilationRegression
