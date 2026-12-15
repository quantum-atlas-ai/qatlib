/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.BornDistribution
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Clean predicates for an adjacency-list oracle

For a fixed row, two forward additive list lookups implement a Boolean predicate on the
port and the returned label, with a clean label register. A separate one-query readout
returns the label after a port has been measured. Both operations use the same oracle
on the full row and port address.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.GraphConnect.AccessClock

variable {R I G : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
  [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- The row, port, Boolean answer, and additive label registers of a list lookup. -/
abbrev ListRegisters (R I G : Type) := (R × (I × Bool)) × G

/-- The original list oracle on all row and port addresses. -/
noncomputable def listOracle (entry : R → I → G) :
    Matrix (ListRegisters R I G) (ListRegisters R I G) ℂ :=
  AddOracle fun p : R × (I × Bool) => entry p.1 p.2.1

/-- Negate the label without changing the address or the Boolean answer. -/
def negateLabel (p : ListRegisters R I G) : ListRegisters R I G :=
  (p.1, -p.2)

/-- Use the known predicate to flip the Boolean answer while keeping the looked-up label. -/
def flipAnswer (accept : I → G → Bool) (p : ListRegisters R I G) :
    ListRegisters R I G :=
  ((p.1.1, p.1.2.1, p.1.2.2 ^^ accept p.1.2.1 p.2), p.2)

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
/-- Label negation is its own inverse. -/
private theorem negateLabel_involutive : Function.Involutive (negateLabel (R := R) (I := I) (G := G)) := by
  rintro ⟨p, z⟩
  simp [negateLabel]

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [AddCommGroup G] in
/-- Flipping the answer twice evaluates the same predicate and restores the answer. -/
private theorem flipAnswer_involutive (accept : I → G → Bool) :
    Function.Involutive (flipAnswer (R := R) accept) := by
  rintro ⟨⟨r, i, b⟩, z⟩
  simp [flipAnswer]

/-- Look up the label, flip the answer, and uncompute with a second forward query. -/
noncomputable def listMarkWord (accept : I → G → Bool) : Circuit (ListRegisters R I G) :=
  [.query, .gate (permMatrix (flipAnswer accept)), .gate (permMatrix negateLabel),
    .query, .gate (permMatrix negateLabel)]

/-- A list predicate uses two forward queries and unitary non-query gates. -/
theorem list_mark_word_resources (accept : I → G → Bool) :
    QueryCount (listMarkWord (R := R) accept) = 2 ∧
      IsUnitaryCircuit (listMarkWord (R := R) accept) := by
  constructor
  · rfl
  · simp [listMarkWord, permMatrix_unitary (flipAnswer_involutive (R := R) accept),
      permMatrix_unitary (negateLabel_involutive (R := R) (I := I) (G := G))]

/-- The clean row embedding retains the fixed row and adds an initially zero label. -/
noncomputable def listRowState (r : R) (ψ : QState (I × Bool)) :
    QState (ListRegisters R I G) :=
  TensorState (TensorState (Ket r) ψ) (Ket 0)

/-- On an arbitrary port-answer superposition in a fixed row, the predicate word performs
the clean Boolean query and restores the label to zero. -/
theorem list_mark_word_run (entry : R → I → G) (accept : I → G → Bool)
    (r : R) (ψ : QState (I × Bool)) :
    Run (listOracle entry) (listMarkWord accept) (listRowState r ψ) =
      listRowState r (ApplyGate (BitOracleOn fun i => accept i (entry r i)) ψ) := by
  funext p
  obtain ⟨⟨s, i, b⟩, z⟩ := p
  simp only [listOracle, listMarkWord, Run, listRowState,
    applyGate_permMatrix (negateLabel_involutive (R := R) (I := I) (G := G)),
    applyGate_permMatrix (flipAnswer_involutive (R := R) accept), negateLabel, flipAnswer,
    applyGate_addOracle, applyGate_bitOracleOn, BitFlip, TensorState,
    Qatlib.Foundations.PureStateMath.Ket, neg_sub]
  by_cases hs : s = r
  · subst s
    by_cases hz : z = 0
    · subst z
      simp
    · simp [hz]
  · simp [hs]

/-- Replace every Boolean query by a clean list predicate and extend every known gate
by identities on the row and label registers. -/
noncomputable def listSearchWord (accept : I → G → Bool) :
    Circuit (I × Bool) → Circuit (ListRegisters R I G)
  | [] => []
  | .gate U :: c => .gate (TensorGate (TensorGate (1 : Matrix R R ℂ) U) (1 : Matrix G G ℂ))
      :: listSearchWord accept c
  | .query :: c => listMarkWord accept ++ listSearchWord accept c

/-- The compiled word preserves execution on the clean fixed row and pays precisely twice
the number of Boolean queries. -/
theorem list_search_word_simulates (entry : R → I → G) (accept : I → G → Bool)
    (r : R) (c : Circuit (I × Bool)) (ψ : QState (I × Bool)) :
    QueryCount (listSearchWord (R := R) accept c) = 2 * QueryCount c ∧
      Run (listOracle entry) (listSearchWord accept c) (listRowState r ψ) =
        listRowState r (Run (BitOracleOn fun i => accept i (entry r i)) c ψ) := by
  induction c generalizing ψ with
  | nil => exact ⟨rfl, rfl⟩
  | cons step c ih =>
    cases step with
    | gate U =>
      refine ⟨(ih ψ).1, ?_⟩
      simp only [listSearchWord, Run, listRowState, applyGate_tensorGate, applyGate_one]
      exact (ih _).2
    | query =>
      constructor
      · rw [listSearchWord, queryCount_append, (list_mark_word_resources (R := R) accept).1,
          (ih ψ).1, queryCount_query]
        omega
      · rw [listSearchWord, run_append, list_mark_word_run]
        exact (ih _).2

/-- Compilation preserves unitarity of the explicit gates. -/
theorem list_search_word_unitary (accept : I → G → Bool) {c : Circuit (I × Bool)}
    (hc : IsUnitaryCircuit c) : IsUnitaryCircuit (listSearchWord (R := R) accept c) := by
  induction c with
  | nil => exact isUnitaryCircuit_nil
  | cons step c ih =>
    cases step with
    | gate U =>
      obtain ⟨hu, ht⟩ := (isUnitaryCircuit_gate U c).mp hc
      exact (isUnitaryCircuit_gate _ _).mpr
        ⟨tensorGate_unitary (tensorGate_unitary (Submonoid.one_mem _) hu) (Submonoid.one_mem _),
          ih ht⟩
    | query =>
      exact (isUnitaryCircuit_append _ _).mpr
        ⟨(list_mark_word_resources (R := R) accept).2, ih ((isUnitaryCircuit_query c).mp hc)⟩

/-- The compiled phase search returns the same port distribution with the row and all
ancillas preserved. The two list calls for each phase query are included in its cost. -/
theorem list_phase_word_measures (entry : R → I → G) (accept : I → G → Bool)
    (r : R) (c : Circuit I) (ψ : QState I) (ports : Finset I) :
    let word := listSearchWord (R := R) accept (LiftCircuit c)
    let out := Run (listOracle entry) word (listRowState r (TensorState ψ Minus))
    QueryCount word = 2 * QueryCount c ∧
      MeasureProb out
          ((Finset.univ ×ˢ (ports ×ˢ Finset.univ)) ×ˢ Finset.univ) =
        MeasureProb (Run (PhaseOracle fun i => accept i (entry r i)) c ψ) ports := by
  obtain ⟨hcost, hrun⟩ := list_search_word_simulates entry accept r (LiftCircuit c)
    (TensorState ψ Minus)
  refine ⟨hcost.trans (congrArg (2 * ·) (queryCount_liftCircuit c)), ?_⟩
  rw [hrun, run_liftCircuit_bitOracleOn, listRowState,
    measureProb_tensorState_left (normalized_ket (0 : G)),
    measureProb_tensorState_right (normalized_ket r),
    measureProb_tensorState_left normalized_minus]

/-- Verify a measured port with the same clean predicate word, writing the answer into
an initially false Boolean register. -/
theorem list_mark_word_verify (entry : R → I → G) (accept : I → G → Bool)
    (r : R) (i : I) :
    Run (listOracle entry) (listMarkWord accept) (listRowState r (Ket (i, false))) =
      listRowState r (Ket (i, accept i (entry r i))) := by
  rw [list_mark_word_run, applyGate_bitOracleOn_ket, Bool.false_xor]

/-- The output lookup is performed only when the search reports a port. -/
def listReadWord (candidate : Option I) : Circuit (ListRegisters R I G) :=
  match candidate with
  | none => []
  | some _ => [.query]

omit [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [AddCommGroup G] in
/-- A successful port report requires one additional query, and no report costs zero. -/
theorem list_read_word_queries (candidate : Option I) :
    QueryCount (listReadWord (R := R) (G := G) candidate) =
      if candidate.isSome then 1 else 0 := by
  cases candidate <;> rfl

/-- Read the exact label of a reported basis port using the same full list oracle. -/
theorem list_read_word_run (entry : R → I → G) (r : R) (i : I) (b : Bool) :
    Run (listOracle entry) (listReadWord (some i)) (Ket ((r, i, b), 0)) =
      Ket ((r, i, b), entry r i) := by
  simp [listReadWord, run_query, listOracle, applyGate_addOracle_ket]

/-- Measure the candidate's returned label, paying for a lookup only on a reported port. -/
noncomputable def listReadLaw (entry : R → I → G) (r : R) :
    Option I → PMF (Option G × ℕ)
  | none => PMF.pure (none, 0)
  | some i =>
    let c := listReadWord (R := R) (G := G) (some i)
    (bornDistribution (Run (listOracle entry) c (Ket ((r, i, false), 0)))
      (by rw [list_read_word_run]; exact normalized_ket _)).map
      (fun p => (some p.2, QueryCount c))

/-- The one-query readout is deterministic conditioned on the measured port. -/
theorem list_read_law_eq (entry : R → I → G) (r : R) (candidate : Option I) :
    listReadLaw entry r candidate =
      PMF.pure (candidate.map (entry r), if candidate.isSome then 1 else 0) := by
  cases candidate with
  | none => rfl
  | some i =>
    simp only [listReadLaw, list_read_word_run, bornDistribution_ket, PMF.pure_map,
      list_read_word_queries]
    rfl

/-- Compose a costed marking-search law with actual list readout, counting both forward
queries for each marking call, plus the final lookup whenever a port is returned. -/
noncomputable def listOutputLaw (entry : R → I → G) (r : R)
    (search : PMF (Option I × ℕ)) : PMF (Option G × ℕ) :=
  search.bind fun out =>
    (listReadLaw entry r out.1).map fun label => (label.1, 2 * out.2 + label.2)

/-- The combined law maps a measured port to its true label and gives its exact list-query
ledger when the input law counts logical Boolean queries. -/
theorem list_output_law_eq (entry : R → I → G) (r : R) (search : PMF (Option I × ℕ)) :
    listOutputLaw entry r search =
      search.map (fun out => (out.1.map (entry r), 2 * out.2 + if out.1.isSome then 1 else 0)) := by
  simp only [listOutputLaw, list_read_law_eq, PMF.pure_map]
  rfl

/-- Code an absent neighbor by zero and a present vertex by its positive successor. -/
def encodeNeighbor {n : ℕ} : Option (Fin n) → Fin (n + 1)
  | none => 0
  | some v => v.succ

/-- Interpret the zero label as a hole and positive labels as vertices. -/
def decodeNeighbor {n : ℕ} (z : Fin (n + 1)) : Option (Fin n) :=
  Fin.cases none some z

/-- Decoding a source list entry preserves both genuine neighbors and holes. -/
@[simp] theorem decode_encode_neighbor {n : ℕ} (entry : Option (Fin n)) :
    decodeNeighbor (encodeNeighbor entry) = entry := by
  cases entry <;> rfl

/-- Apply a known vertex predicate only when the returned list entry is a genuine neighbor. -/
def acceptNeighbor {I : Type} {n : ℕ} (accept : I → Fin n → Bool)
    (i : I) (label : Fin (n + 1)) : Bool :=
  match decodeNeighbor label with
  | none => false
  | some v => accept i v

/-- A hole never passes the vertex predicate. -/
@[simp] theorem accept_neighbor_hole {I : Type} {n : ℕ} (accept : I → Fin n → Bool) (i : I) :
    acceptNeighbor accept i (encodeNeighbor none) = false := rfl

/-- A genuine neighbor passes precisely when the known predicate holds. -/
@[simp] theorem accept_neighbor_some {I : Type} {n : ℕ} (accept : I → Fin n → Bool)
    (i : I) (v : Fin n) :
    acceptNeighbor accept i (encodeNeighbor (some v)) = accept i v := rfl

end Qatlib.Concepts.GraphConnect.AccessClock
