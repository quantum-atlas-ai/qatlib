/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Tactic.FinCases

/-!
# Components of a disconnected strongly regular graph

[Severini2003], pp. 4–5, uses the classification of disconnected strongly
regular graphs. Vertices in different components have no common neighbor,
so the common-neighbor parameter for nonedges is zero. This forces every
component to be a clique. Regular degree then fixes their common size.
Two disjoint edges show why the two common-neighbor clauses in the source
are implications when the two parameters coincide.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.UnitaryDigraph.MainResults.RegularComponents

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l μ : ℕ}

/-- A pair in different components forces the nonedge common-neighbor count to vanish. -/
theorem common_count_zero (h : G.IsSRGWith n k l μ)
    {u v : V} (huv : ¬ G.Reachable u v) : μ = 0 := by
  have hne : u ≠ v := fun e => huv (e ▸ SimpleGraph.Reachable.refl u)
  have hna : ¬ G.Adj u v := fun h => huv h.reachable
  have hempty : IsEmpty (G.commonNeighbors u v) := ⟨fun w => by
    obtain ⟨huw, hvw⟩ := (SimpleGraph.mem_commonNeighbors G).mp w.property
    exact huv (huw.reachable.trans hvw.symm.reachable)⟩
  exact (h.of_not_adj hne hna).symm.trans (Fintype.card_eq_zero_iff.mpr hempty)

/-- Within a component of a disconnected strongly regular graph,
two distinct vertices are adjacent. -/
theorem component_clique (h : G.IsSRGWith n k l μ) {s t : V}
    (hst : ¬ G.Reachable s t) {u v : V} :
    G.Reachable u v ↔ u = v ∨ G.Adj u v := by
  have hzero := common_count_zero h hst
  have hstep {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
      a = c ∨ G.Adj a c := by
    by_cases heq : a = c
    · exact Or.inl heq
    · right
      by_contra hna
      have hcard := h.of_not_adj heq hna
      have hpos : 0 < Fintype.card (G.commonNeighbors a c) :=
        Fintype.card_pos_iff.mpr ⟨⟨b, (SimpleGraph.mem_commonNeighbors G).mpr ⟨hab, hbc.symm⟩⟩⟩
      rw [hcard, hzero] at hpos
      exact (Nat.lt_irrefl 0) hpos
  constructor
  · intro hp
    rw [SimpleGraph.reachable_eq_reflTransGen] at hp
    induction hp with
    | refl => exact Or.inl rfl
    | tail _ hl ih =>
        rcases ih with heq | hadj
        · exact Or.inr (heq ▸ hl)
        · exact hstep hadj hl
  · rintro (rfl | ha)
    · exact SimpleGraph.Reachable.refl u
    · exact ha.reachable

/-- Every component contains exactly the regular degree plus one vertices. -/
theorem component_card (h : G.IsSRGWith n k l μ) {s t : V}
    (hst : ¬ G.Reachable s t) (u : V) :
    Nat.card {v : V // G.Reachable u v} = k + 1 := by
  classical
  let : Fintype {v : V // G.Reachable u v} := Fintype.ofFinite _
  let st : Finset V := insert u (G.neighborFinset u)
  have he : {v : V | G.Reachable u v} = (st : Set V) := by
    ext v
    change G.Reachable u v ↔ v ∈ st
    rw [component_clique h hst]
    simp only [st, Finset.mem_insert, SimpleGraph.mem_neighborFinset, eq_comm]
  have hmem (v : V) : v ∈ st ↔ G.Reachable u v :=
    (Set.ext_iff.mp he v).symm
  have hself : u ∉ G.neighborFinset u := by
    simpa only [SimpleGraph.mem_neighborFinset] using (G.irrefl (v := u))
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype st hmem]
  rw [Finset.card_insert_of_notMem hself, SimpleGraph.card_neighborFinset_eq_degree, h.regular u]

/-- A disconnected strongly regular graph is a disjoint union of equally
sized loopless complete graphs, with one copy for each connected component. -/
theorem ordered_clique_union (h : G.IsSRGWith n k l μ) {s t : V}
    (hst : ¬ G.Reachable s t) :
    ∃ e : V ≃ G.ConnectedComponent × Fin (k + 1), ∀ u v,
      G.Adj u v ↔ (e u).1 = (e v).1 ∧ (e u).2 ≠ (e v).2 := by
  classical
  let component := G.connectedComponentMk
  have hf (c : G.ConnectedComponent) : Nat.card {v : V // component v = c} = k + 1 := by
    refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) c
    let eqv : {v : V // component v = component u} ≃ {v : V // G.Reachable u v} :=
      Equiv.subtypeEquivRight fun _ => SimpleGraph.ConnectedComponent.eq.trans
        ⟨fun h => h.symm, fun h => h.symm⟩
    rw [Nat.card_congr eqv]
    exact component_card h hst u
  let fibers (c : G.ConnectedComponent) : {v : V // component v = c} ≃ Fin (k + 1) :=
    let : Fintype {v : V // component v = c} := Fintype.ofFinite _
    Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hf c)
  let e : V ≃ G.ConnectedComponent × Fin (k + 1) :=
    (Equiv.sigmaFiberEquiv component).symm.trans
      ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaEquivProd _ _))
  refine ⟨e, fun u v => ?_⟩
  have first : ∀ x, (e x).1 = component x := fun _ => rfl
  constructor
  · intro hadj
    have heq : (e u).1 = (e v).1 := by
      simpa only [first] using SimpleGraph.ConnectedComponent.sound hadj.reachable
    refine ⟨heq, fun hs => hadj.ne (e.injective (Prod.ext heq hs))⟩
  · rintro ⟨heq, hne⟩
    have hr : G.Reachable u v := SimpleGraph.ConnectedComponent.exact (by
      simpa only [first] using heq)
    rcases (component_clique h hst).mp hr with (rfl | hadj)
    · exact (hne rfl).elim
    · exact hadj

/-- Number the components and their vertices using the same index order as the clique union. -/
theorem fin_clique_union (h : G.IsSRGWith n k l μ) {s t : V}
    (hst : ¬ G.Reachable s t) :
    ∃ e : V ≃ Fin (k + 1) × Fin (Nat.card G.ConnectedComponent), ∀ u v,
      G.Adj u v ↔ (e u).2 = (e v).2 ∧ (e u).1 ≠ (e v).1 := by
  classical
  obtain ⟨e, he⟩ := ordered_clique_union h hst
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let number : G.ConnectedComponent ≃ Fin (Nat.card G.ConnectedComponent) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card).symm
  let perm := e.trans ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) number))
  refine ⟨perm, fun u v => ?_⟩
  change G.Adj u v ↔ number (e u).1 = number (e v).1 ∧ (e u).2 ≠ (e v).2
  exact (he u v).trans (and_congr ⟨congrArg number, fun h => number.injective h⟩ Iff.rfl)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Two nonempty cliques with distinct indices cannot be joined by a walk. -/
theorem different_cliques {r m : ℕ} (hr : 1 < r) (hm : 0 < m)
    (e : V ≃ Fin m × Fin r)
    (shape : ∀ u v, G.Adj u v ↔ (e u).2 = (e v).2 ∧ (e u).1 ≠ (e v).1) :
    ∃ u v, ¬ G.Reachable u v := by
  let a : Fin m := ⟨0, hm⟩
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, hr⟩
  refine ⟨e.symm (a, i), e.symm (a, j), fun h => ?_⟩
  have same_index {u v : V} (path : G.Reachable u v) : (e u).2 = (e v).2 := by
    rw [SimpleGraph.reachable_eq_reflTransGen] at path
    induction path with
    | refl => rfl
    | tail _ step ih => exact ih.trans ((shape _ _).mp step).1
  have hij : i = j := by simpa only [Equiv.apply_symm_apply] using same_index h
  have contradiction : (0 : ℕ) = 1 := congrArg Fin.val hij
  omega

/-- A strongly regular graph has vertices in distinct components exactly when it
is a union of more than one clique of size equal to the degree plus one. -/
theorem disconnected_iff_clique_union (h : G.IsSRGWith n k l μ) :
    (∃ u v, ¬ G.Reachable u v) ↔
      ∃ r : ℕ, 1 < r ∧ ∃ e : V ≃ Fin (k + 1) × Fin r, ∀ u v,
        G.Adj u v ↔ (e u).2 = (e v).2 ∧ (e u).1 ≠ (e v).1 := by
  constructor
  · rintro ⟨u, v, huv⟩
    classical
    let : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hne : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
      fun same => huv (SimpleGraph.ConnectedComponent.exact same)
    let : Nontrivial G.ConnectedComponent := ⟨⟨_, _, hne⟩⟩
    have hcard : 1 < Nat.card G.ConnectedComponent := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact ⟨_, hcard, fin_clique_union h huv⟩
  · rintro ⟨r, hr, e, shape⟩
    exact different_cliques hr (by omega) e shape

/-- Two copies of a single edge, with the second coordinate indexing the copy. -/
def matching : SimpleGraph (Fin 2 × Fin 2) where
  Adj u v := u.2 = v.2 ∧ u.1 ≠ v.1
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := fun _ h => h.2 rfl

/-- Adjacency in the disjoint matching is decidable by its two coordinates. -/
instance matching_decidable : DecidableRel matching.Adj :=
  fun u v => inferInstanceAs (Decidable (u.2 = v.2 ∧ u.1 ≠ v.1))

/-- Any distinct pair has zero common neighbors in the matching. -/
theorem matching_count {u v : Fin 2 × Fin 2} (huv : u ≠ v) :
    Fintype.card (matching.commonNeighbors u v) = 0 := by
  have distinct : ∀ a b c : Fin 2 × Fin 2, a ≠ b → ¬(matching.Adj a c ∧ matching.Adj b c) := by
    decide
  exact Fintype.card_eq_zero_iff.mpr
    ⟨fun z => distinct u v z huv ((SimpleGraph.mem_commonNeighbors matching).mp z.property)⟩

/-- The matching satisfies the standard strongly regular conditions with equal parameters. -/
theorem matching_srg : matching.IsSRGWith 4 1 0 0 where
  card := by decide
  regular := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  of_adj _ _ h := matching_count h.ne
  of_not_adj _ _ h _ := matching_count h

/-- Neither printed converse in the definition holds for the paper's matching family. -/
theorem matching_converses_fail :
    (∃ u v : Fin 2 × Fin 2, u ≠ v ∧ ¬ matching.Adj u v ∧
      Fintype.card (matching.commonNeighbors u v) = 0) ∧
    (∃ u v : Fin 2 × Fin 2, u ≠ v ∧ matching.Adj u v ∧
      Fintype.card (matching.commonNeighbors u v) = 0) := by
  constructor
  · refine ⟨(0, 0), (0, 1), by decide, by decide, matching_count (by decide)⟩
  · refine ⟨(0, 0), (1, 0), by decide, by decide, matching_count (by decide)⟩

end Qatlib.Papers.UnitaryDigraph.MainResults.RegularComponents
