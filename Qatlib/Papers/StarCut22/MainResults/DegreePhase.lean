/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.DegreeQuery
public import Qatlib.Papers.StarCut22.MainResults.SimpleCutReadout

@[expose] public section

/-!
# Coherent comparisons for the minimum-degree search

[ApersEtAl22], Lemma 4.11, invokes quantum minimum finding using
coherent degree queries. A comparison computes the singleton cut,
applies a comparison phase, and reverses the computation. Reversing
an additive oracle uses the same query with its answer register
negated before and after the query.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.CircuitLang.WirePerm (permBijKet permBijUni)
open Qatlib.Concepts.GraphQuery.CoherentCutOracle
open Qatlib.Concepts.HspRecovery.CyclicRecovery (addOracleEquiv_apply)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.StarCut22.MainResults

variable {V G : Type*} [DecidableEq V] [AddCommGroup G]

/-- Negate the answer register without changing the input or address. -/
def degreeAnswerNeg : Equiv.Perm (DegreeRegisters V G) where
  toFun p := (p.1, p.2.1, -p.2.2)
  invFun p := (p.1, p.2.1, -p.2.2)
  left_inv p := by rcases p with ⟨v, a, y⟩; simp
  right_inv p := by rcases p with ⟨v, a, y⟩; simp

variable [Fintype V] [Fintype G] [DecidableEq G]

/-- Reverse a degree computation using one ordinary cut query. -/
noncomputable def undoDegree : Circuit (DegreeRegisters V G) :=
  [Step.gate (permMatrix wireSingleton), Step.gate (permMatrix degreeAnswerNeg), Step.query,
    Step.gate (permMatrix degreeAnswerNeg), Step.gate (permMatrix wireSingleton.symm)]

/-- The inverse degree circuit clears the answer and the temporary address. -/
theorem undo_degree_readout (encode : ℕ → G) (g : WeightedGraph V) (v : V) :
    Run (addressedCut encode g) undoDegree (Ket (v, ∅, encode (adjacencyResponse g Finset.univ v))) =
      Ket (v, ∅, 0) := by
  simp only [undoDegree, run_gate, run_query, run_nil, addressedCut]
  rw [permBijKet, permBijKet, permBijKet, permBijKet, permBijKet]
  simp [wireSingleton, degreeAnswerNeg, Equiv.prodCongr_apply, Prod.map_apply, cutPermutation,
    adjacency_all_eq_singleton_cut]

/-- The comparison phase depends on the input index and the decoded answer.
Allowing the index accounts for deterministic tie breaking in minimum finding. -/
noncomputable def degreeComparisonSign (mark : V → G → Bool) (p : DegreeRegisters V G) : ℂ :=
  if mark p.1 p.2.2 then -1 else 1

omit [AddCommGroup G] in
/-- The comparison phase is a unitary diagonal gate. -/
theorem degree_comparison_unitary (mark : V → G → Bool) :
    Matrix.diagonal (degreeComparisonSign mark) ∈ Matrix.unitaryGroup (DegreeRegisters V G) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro p
  by_cases h : mark p.1 p.2.2 <;> simp [degreeComparisonSign, h]

/-- Computing a marked degree, applying its phase, and uncomputing exposes
a clean phase oracle. -/
noncomputable def degreeComparison (mark : V → G → Bool) : Circuit (DegreeRegisters V G) :=
  degreeCircuit ++ Step.gate (Matrix.diagonal (degreeComparisonSign mark)) :: undoDegree

/-- The threshold phase uses two cut queries. The remaining instructions are
unitary address wiring or comparison gates. -/
theorem degree_comparison_cost (mark : V → G → Bool) :
    QueryCount (degreeComparison mark) = 2 ∧ IsUnitaryCircuit (degreeComparison mark) := by
  constructor
  · rfl
  · simp only [degreeComparison, degreeCircuit, undoDegree, isUnitaryCircuit_append,
      isUnitaryCircuit_gate, isUnitaryCircuit_query, isUnitaryCircuit_nil, permBijUni,
      degree_comparison_unitary, and_self]

private theorem degree_run_smul {I : Type*} [Fintype I] (M : Matrix I I ℂ) (c : Circuit I)
    (z : ℂ) (x : QState I) : Run M c (z • x) = z • Run M c x := by
  induction c generalizing x with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp only [run_gate, run_query, ApplyGate, Matrix.mulVec_smul, ih]

omit [AddCommGroup G] in
private theorem degree_diagonal_ket (d : DegreeRegisters V G → ℂ) (p : DegreeRegisters V G) :
    ApplyGate (Matrix.diagonal d) (Ket p) = d p • Ket p := by
  funext q
  rw [applyGate_diagonal]
  by_cases h : q = p <;> simp [Qatlib.Foundations.PureStateMath.Ket, h]

/-- Starting from clean scratch, the threshold circuit applies exactly
the Boolean comparison sign of the queried vertex degree. -/
theorem degree_comparison_readout (mark : V → G → Bool) (encode : ℕ → G)
    (g : WeightedGraph V) (v : V) :
    Run (addressedCut encode g) (degreeComparison mark) (Ket (v, ∅, 0)) =
      (if mark v (encode (adjacencyResponse g Finset.univ v)) then (-1 : ℂ) else 1) • Ket (v, ∅, 0) := by
  rw [degreeComparison, run_append, degree_circuit_readout, run_gate, degree_diagonal_ket,
    degree_run_smul, undo_degree_readout]
  rfl

/-- A simple graph's degree is an exact natural number in the response
register used to evaluate the comparison. -/
theorem simple_degree_codec (n : ℕ) (g : WeightedGraph (Fin n))
    (hsimple : ∀ u v, g.weight u v ≤ 1) (v : Fin n) :
    ((adjacencyResponse g Finset.univ v : ℕ) : ZMod (n * n + 1)).val =
      adjacencyResponse g Finset.univ v := by
  rw [adjacency_all_eq_singleton_cut]
  exact simple_cut_codec n g hsimple _

end Qatlib.Papers.StarCut22.MainResults
