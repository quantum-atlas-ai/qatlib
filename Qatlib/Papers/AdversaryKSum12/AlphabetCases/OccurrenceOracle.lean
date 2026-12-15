/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.NoMarkDecision.BudgetedFind

/-!
# Finding the next occurrence using group-valued queries

In [BelovsSpalek2012], §1, a search stage marks indices carrying a chosen group element
outside a previously found set. Two forward additive input queries suffice for a clean
Boolean query, using negation of the work register to implement uncomputation.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.HspRecovery.CyclicRecovery Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SearchStopping.NoMarkDecision

namespace Qatlib.Papers.AdversaryKSum12.AlphabetCases

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Negate the work symbol, preserving the query index and Boolean answer. -/
def negateWork (p : (Fin n × Bool) × G) : (Fin n × Bool) × G := (p.1, -p.2)

/-- The comparison with the requested symbol flips the answer bit only at fresh indices. -/
def compareWork (seen : Finset (Fin n)) (g : G) (p : (Fin n × Bool) × G) :
    (Fin n × Bool) × G :=
  ((p.1.1, p.1.2 ^^ decide (p.1.1 ∉ seen ∧ p.2 = g)), p.2)

omit [Fintype G] [DecidableEq G] in
/-- Work negation is its own inverse. -/
private theorem neg_involutive : Function.Involutive (negateWork (n := n) (G := G)) := by
  rintro ⟨a,z⟩
  simp [negateWork]

omit [AddCommGroup G] [Fintype G] in
/-- Repeating the comparison leaves every basis state unchanged. -/
private theorem cmp_involutive (seen : Finset (Fin n)) (g : G) :
    Function.Involutive (compareWork seen g) := by
  rintro ⟨⟨i,b⟩,z⟩
  simp [compareWork]

/-- Compute the input symbol, compare it and undo the symbol lookup using a second
forward query conjugated by work negation. -/
noncomputable def occurrenceWord (seen : Finset (Fin n)) (g : G) :
    Circuit ((Fin n × Bool) × G) :=
  [.query, .gate (permMatrix (compareWork seen g)), .gate (permMatrix negateWork),
    .query, .gate (permMatrix negateWork)]

/-- The implementation uses two forward input queries and only unitary non-query gates. -/
theorem occurrenceWord_resources (seen : Finset (Fin n)) (g : G) :
    QueryCount (occurrenceWord seen g) = 2 ∧ IsUnitaryCircuit (occurrenceWord seen g) := by
  constructor
  · rfl
  · simp [occurrenceWord, permMatrix_unitary (cmp_involutive seen g),
      permMatrix_unitary (neg_involutive (n := n) (G := G))]

/-- On a clean label register the whole circuit acts as the fresh-occurrence Boolean
oracle on an arbitrary address-answer superposition and restores the label register. -/
theorem occurrenceWord_run (x : Fin n → G) (seen : Finset (Fin n)) (g : G)
    (ψ : QState (Fin n × Bool)) :
    Run (AddOracle (fun p : Fin n × Bool => x p.1)) (occurrenceWord seen g)
        (TensorState ψ (Ket 0)) =
      TensorState (ApplyGate (BitOracleOn fun i => decide (i ∉ seen ∧ x i = g)) ψ) (Ket 0) := by
  funext p
  obtain ⟨⟨i,b⟩,z⟩ := p
  simp only [occurrenceWord, Run, applyGate_permMatrix (neg_involutive (n := n) (G := G)),
    applyGate_permMatrix (cmp_involutive seen g), negateWork, compareWork, applyGate_addOracle,
    applyGate_bitOracleOn, BitFlip, TensorState, Ket, neg_sub]
  by_cases hz : z = 0
  · subst z
    simp
  · simp [hz]

omit [AddCommGroup G] [Fintype G] in

/-- Every stage of the occurrence search has a history-independent allowance in actual
input queries. With a remaining mark, the probability of exhausting it is at most
`(3/4)^reps`. A reported index with the wrong label or an already used index has zero mass. -/
theorem occurrence_window_budget (hn : 0 < n) (reps : ℕ) :
    ∃ budget : ℕ, 2 * (budget : ℝ) ≤ 2 * reps * (Real.sqrt n + 1) ∧
      ∀ (x : Fin n → G) (seen : Finset (Fin n)) (g : G),
        let f := fun i => decide (i ∉ seen ∧ x i = g)
        (∀ i, f i = false → findEventMass f budget (fun r => r.1 = some i) = 0) ∧
        ((∀ i, f i = false) → findEventMass f budget (fun r => r.1 = none) = 1) ∧
        ((∃ i, f i = true) → findEventMass f budget (fun r => r.1 = none) ≤ (3 / 4 : ℝ) ^ reps) := by
  obtain ⟨budget, hcost, hlaw⟩ := uniform_budgeted_find (I := Fin n) (by simpa using hn) reps
  refine ⟨budget, ?_, fun x seen g => hlaw _⟩
  simp only [Fintype.card_fin] at hcost
  linarith

/-- Replace every Boolean query in a search word by the clean two-query occurrence test
and tensor every input-independent gate with identity on the label register. -/
noncomputable def occurrenceCircuit (seen : Finset (Fin n)) (g : G) :
    Circuit (Fin n × Bool) → Circuit ((Fin n × Bool) × G)
  | [] => []
  | .gate U :: c => .gate (TensorGate U 1) :: occurrenceCircuit seen g c
  | .query :: c => occurrenceWord seen g ++ occurrenceCircuit seen g c

/-- Each Boolean query costs exactly two input queries, for any sequence of Grover and
verification gates. The simulator preserves the run on arbitrary states and restores the
clean work symbol after every call. -/
theorem occurrenceCircuit_simulates (x : Fin n → G) (seen : Finset (Fin n)) (g : G)
    (c : Circuit (Fin n × Bool)) (ψ : QState (Fin n × Bool)) :
    QueryCount (occurrenceCircuit seen g c) = 2 * QueryCount c ∧
      Run (AddOracle (fun p : Fin n × Bool => x p.1)) (occurrenceCircuit seen g c)
        (TensorState ψ (Ket 0)) =
      TensorState (Run (BitOracleOn fun i => decide (i ∉ seen ∧ x i = g)) c ψ) (Ket 0) := by
  induction c generalizing ψ with
  | nil => exact ⟨rfl, rfl⟩
  | cons step c ih =>
    cases step with
    | gate U =>
      refine ⟨(ih ψ).1, ?_⟩
      simp only [occurrenceCircuit, Run, applyGate_tensorGate, applyGate_one]
      exact (ih _).2
    | query =>
      constructor
      · rw [occurrenceCircuit, queryCount_append, (occurrenceWord_resources seen g).1,
          (ih ψ).1, queryCount_query]
        omega
      · rw [occurrenceCircuit, run_append, occurrenceWord_run]
        exact (ih _).2

/-- Unitary search words compile into unitary gates on the expanded workspace. -/
theorem occurrenceCircuit_unitary (seen : Finset (Fin n)) (g : G) {c : Circuit (Fin n × Bool)}
    (hc : IsUnitaryCircuit c) : IsUnitaryCircuit (occurrenceCircuit seen g c) := by
  induction c with
  | nil => exact isUnitaryCircuit_nil
  | cons step c ih =>
    cases step with
    | gate U =>
      obtain ⟨hu,ht⟩ := (isUnitaryCircuit_gate U c).mp hc
      exact (isUnitaryCircuit_gate _ _).mpr
        ⟨tensorGate_unitary hu (Submonoid.one_mem _), ih ht⟩
    | query =>
      exact (isUnitaryCircuit_append _ _).mpr
        ⟨(occurrenceWord_resources seen g).2, ih ((isUnitaryCircuit_query c).mp hc)⟩

end Qatlib.Papers.AdversaryKSum12.AlphabetCases
