/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.ForestPatterns
public import Qatlib.Papers.UnitaryDigraph.MainResults.SmallPatterns
public import Qatlib.Papers.UnitaryDigraph.MainResults.Permutation

@[expose] public section

/-!
# Corrected permutation-equivalent path, cycle and tree patterns

Propositions 1 and 2 of [Severini2003] allow independent permutations of the
rows and columns. The exact support classifications remain valid after those
permutations. The two-vertex path satisfies the source's no-source and no-sink
conditions and is also an undirected tree.
-/

set_option autoImplicit false
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Permutation
open Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular
open Qatlib.Papers.UnitaryDigraph.MainResults.SmallPatterns
open Qatlib.Papers.UnitaryDigraph.MainResults.ForestPatterns

namespace Qatlib.Papers.UnitaryDigraph.MainResults.PermutedPatterns

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exact path criterion after independent permutations of rows and columns. -/
theorem permuted_path_iff {D : Digraph V} {n : ℕ} (h : PermEquivalentTo D (nPath n)) :
    IsUnitaryDigraph D ↔ n = 0 ∨ n = 2 := (lemma2 h).trans (path_unitary_iff n)

/-- Exact looped-path criterion after independent permutations of rows and columns. -/
theorem permuted_looped_path_iff {D : Digraph V} {n : ℕ} (h : PermEquivalentTo D (nPathLoops n)) :
    IsUnitaryDigraph D ↔ n ≤ 2 := (lemma2 h).trans (looped_path_unitary_iff n)

/-- Exact bidirected-cycle criterion after independent permutations of rows and columns. -/
theorem permuted_cycle_iff {D : Digraph V} {n : ℕ} (h : PermEquivalentTo D (nCycle n)) :
    IsUnitaryDigraph D ↔ n ≤ 2 ∨ n = 4 := (lemma2 h).trans (cycle_unitary_iff n)

/-- The forest case of Proposition 2, including every disjoint family of edges
whose permutation matrix realizes the support. -/
theorem permuted_forest_iff {W : Type} [Fintype W] [DecidableEq W]
    {D : Digraph V} {F : Digraph W} (hp : PermEquivalentTo D F)
    (hs : ∀ ⦃i j⦄, F.Adj i j → F.Adj j i) (hl : ∀ i, ¬ F.Adj i i) (ht : IsTree F) :
    IsUnitaryDigraph D ↔ ∀ v, ∃! w, F.Adj v w :=
  (lemma2 hp).trans (forest_unitary_iff_unique_neighbor F hs hl ht)

/-- A single undirected edge is a connected tree with a unitary support and
with no zero row or column, within the standing assumptions of Section 2. -/
theorem two_vertex_tree_exception :
    IsTree (nPath 2) ∧ StronglyConnected (nPath 2) ∧
      (∀ v, ((nPath 2).outNbrs v).Nonempty ∧ ((nPath 2).inNbrs v).Nonempty) ∧
      IsUnitaryDigraph (nPath 2) := by
  refine ⟨?_, ?_, fun v => ⟨outNbrs_nonempty_of_isUnitaryDigraph _ two_vertex_path_unitary v,
    inNbrs_nonempty_of_isUnitaryDigraph _ two_vertex_path_unitary v⟩, two_vertex_path_unitary⟩
  · rintro ⟨n, hn, c, hi, _⟩
    have h := Fintype.card_le_of_injective c hi
    simp only [Fintype.card_fin] at h
    omega
  · intro i j
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (Or.inl rfl)
    · exact .single (Or.inr rfl)
    · exact .refl

end Qatlib.Papers.UnitaryDigraph.MainResults.PermutedPatterns
