/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.NoGo.Proposition2
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Unitary support on undirected forests

For Proposition 2 of [Severini2003], interpret the undirected graph as a
symmetric, loopless adjacency relation. A finite forest is a unitary pattern
exactly when each vertex has a unique neighbor. A connected example must
therefore be a single edge, which gives an exception to the printed assertion.
-/

set_option autoImplicit false
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph
open Qatlib.Papers.UnitaryDigraph.MainResults.Quadrangular
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.UnitaryDigraph.MainResults.ForestPatterns

private theorem common_neighbor_unique {V : Type} {D : Digraph V}
    (hs : ∀ ⦃i j⦄, D.Adj i j → D.Adj j i) (hl : ∀ i, ¬ D.Adj i i) (ht : IsTree D)
    {x y u v : V} (hxy : x ≠ y) (hxu : D.Adj x u) (hyu : D.Adj y u)
    (hxv : D.Adj x v) (hyv : D.Adj y v) : u = v := by
  by_contra huv
  have xne : x ≠ u := fun h => hl x (h ▸ hxu)
  have xnv : x ≠ v := fun h => hl x (h ▸ hxv)
  have yne : y ≠ u := fun h => hl y (h ▸ hyu)
  have ynv : y ≠ v := fun h => hl y (h ▸ hyv)
  let c : Fin 4 → V := ![x,u,y,v]
  apply ht
  refine ⟨4, by decide, c, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢ <;> grind
  · intro i
    fin_cases i
    · exact Or.inl hxu
    · exact Or.inl (hs hyu)
    · exact Or.inl hyv
    · exact Or.inl (hs hxv)

/-- Any finite undirected graph having exactly one neighbor at each vertex
is supported by the permutation exchanging the endpoints of the matching. -/
theorem unitary_of_unique_neighbor {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hs : ∀ ⦃i j⦄, D.Adj i j → D.Adj j i) (h : ∀ v, ∃! w, D.Adj v w) :
    IsUnitaryDigraph D := by
  classical
  choose m hm huniq using h
  have hinv : Function.Involutive m := fun v =>
    (huniq (m v) v (hs (hm v))).symm
  refine ⟨permMatrix m, permMatrix_unitary hinv, ?_⟩
  intro i j
  change (if i = m j then (1 : ℂ) else 0) ≠ 0 ↔ _
  by_cases h' : i = m j
  · subst i
    simp [hs (hm j)]
  · have hn : ¬D.Adj i j := fun hij => h' (huniq j i (hs hij))
    simp [h', hn]

/-- A symmetric loopless forest supports a unitary matrix exactly when its
edges form a perfect matching, including the empty forest. -/
theorem forest_unitary_iff_unique_neighbor {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hs : ∀ ⦃i j⦄, D.Adj i j → D.Adj j i) (hl : ∀ i, ¬ D.Adj i i)
    (ht : IsTree D) : IsUnitaryDigraph D ↔ ∀ v, ∃! w, D.Adj v w := by
  refine ⟨?_, unitary_of_unique_neighbor D hs⟩
  intro hU v
  obtain ⟨x,hx⟩ := outNbrs_nonempty_of_isUnitaryDigraph D hU v
  have hvx := mem_outNbrs.mp hx
  refine ⟨x, hvx, ?_⟩
  intro y hvy
  by_contra hyx
  have hinter : D.outNbrs y ∩ D.outNbrs x = {v} := by
    ext u
    simp only [Set.mem_inter_iff, mem_outNbrs, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy,hx'⟩
      exact common_neighbor_unique hs hl ht hyx hy hx' (hs hvy) (hs hvx)
    · rintro rfl
      exact ⟨hs hvy, hs hvx⟩
  have hbad := outQuadrangular_of_isUnitaryDigraph D hU y x hyx
  rw [hinter, Set.ncard_singleton] at hbad
  exact hbad rfl

/-- A connected undirected forest with a unitary support pattern has at most
two vertices. Its connected component of a vertex consists of the endpoints
of the matching edge at that vertex. -/
theorem connected_unitary_forest_size {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hs : ∀ ⦃i j⦄, D.Adj i j → D.Adj j i) (hl : ∀ i, ¬ D.Adj i i)
    (ht : IsTree D) (hconn : StronglyConnected D) (hu : IsUnitaryDigraph D) :
    Fintype.card V = 2 := by
  classical
  let x : V := Classical.ofNonempty
  have unique := (forest_unitary_iff_unique_neighbor D hs hl ht).mp hu
  obtain ⟨y, hxy, hy⟩ := unique x
  have hne : x ≠ y := by rintro rfl; exact hl x hxy
  have hcovered (z : V) : z = x ∨ z = y := by
    have hr := hconn x z
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rcases ih with e | e
      · rw [e] at hstep
        exact Or.inr (hy _ hstep)
      · rw [e] at hstep
        exact Or.inl ((unique y).unique hstep (hs hxy))
  have hset : Finset.univ = ({x,y} : Finset V) := by
    ext z
    simpa using hcovered z
  change Finset.univ.card = 2
  rw [hset]
  simp [hne]

end Qatlib.Papers.UnitaryDigraph.MainResults.ForestPatterns
