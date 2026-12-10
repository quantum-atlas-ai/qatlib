/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.CutProduct

@[expose] public section

/-!
# The coherent singleton-cut degree query

[StarCut22], Lemma 4.11, computes a vertex degree with one cut query.
Here the vertex may be in superposition, and the query address is reset.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.CircuitLang.WirePerm (permBijKet permBijUni)
open Qatlib.Concepts.GraphQuery.CoherentCutOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.StarCut22.MainResults

variable {V G : Type*} [DecidableEq V]

/-- The vertex input, the temporary cut address, and the degree answer. -/
abbrev DegreeRegisters (V G : Type*) := V × (Finset V × G)

/-- Swap the empty cut address and the singleton selected by the vertex register. -/
def wireSingleton : Equiv.Perm (DegreeRegisters V G) where
  toFun p := (p.1, Equiv.swap ∅ {p.1} p.2.1, p.2.2)
  invFun p := (p.1, Equiv.swap ∅ {p.1} p.2.1, p.2.2)
  left_inv p := by rcases p with ⟨v, a, y⟩; simp
  right_inv p := by rcases p with ⟨v, a, y⟩; simp

variable [Fintype V] [Fintype G] [DecidableEq G]

/-- Prepare the singleton address, apply the cut query, and undo the address. -/
noncomputable def degreeCircuit : Circuit (DegreeRegisters V G) :=
  [Step.gate (permMatrix wireSingleton), Step.query, Step.gate (permMatrix wireSingleton.symm)]

/-- The degree circuit has one oracle instruction and both rewiring gates are unitary. -/
theorem degree_circuit_cost :
    QueryCount (degreeCircuit (V := V) (G := G)) = 1 ∧
      IsUnitaryCircuit (degreeCircuit (V := V) (G := G)) := by
  exact ⟨rfl, by simp [degreeCircuit, permBijUni]⟩

/-- The cut query extended by the untouched vertex register. -/
noncomputable def addressedCut [AddGroup G] (encode : ℕ → G) (g : WeightedGraph V) :
    Matrix (DegreeRegisters V G) (DegreeRegisters V G) ℂ :=
  permMatrix (Equiv.prodCongr (Equiv.refl V) (cutPermutation encode g))

/-- One coherent cut records the chosen degree while returning the address to empty. -/
theorem degree_circuit_readout [AddGroup G] (encode : ℕ → G) (g : WeightedGraph V) (v : V) :
    Run (addressedCut encode g) degreeCircuit (Ket (v, ∅, 0)) =
      Ket (v, ∅, encode (adjacencyResponse g Finset.univ v)) := by
  simp only [degreeCircuit, run_gate, run_query, run_nil, addressedCut]
  rw [permBijKet, permBijKet, permBijKet]
  simp only [wireSingleton, Equiv.coe_fn_mk, Equiv.swap_apply_left, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, cut_permutation_zero, Equiv.symm_mk,
    Equiv.swap_apply_right, adjacency_all_eq_singleton_cut]

end Qatlib.Papers.StarCut22.MainResults
