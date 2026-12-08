/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ApproxDegree20.MainResults.Definitions.QueryCost
public import Mathlib.Data.Sym.Card

@[expose] public section

/-!
# Simple graph properties in the adjacency query model

Section 5 of [AaronsonBenDavidKothariRaoTal2020] queries the unordered pairs of
distinct vertices of an undirected simple graph. A graph property is invariant
under relabeling the vertices. The nontrivial monotone graph-property model
below records these conditions and encodes the graph by exactly
`n.choose 2` Boolean queries.
-/

set_option autoImplicit false

open Qatlib.Papers.ApproxDegree20.MainResults.Definitions
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Sym2

namespace Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery

/-- An unordered pair of distinct vertices that can be queried in the source model. -/
abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- A simple undirected graph is specified by the Boolean presence of each possible edge. -/
abbrev GraphInput (n : ℕ) := Edge n → Bool

/-- The simple graph query domain has exactly one coordinate per unordered pair of distinct
vertices. -/
theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  simpa only [Fintype.card_fin] using (Sym2.card_subtype_not_diag (α := Fin n))

/-- Apply a vertex permutation to the unordered distinct endpoints of an edge. -/
def permuteEdge {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨e.val.map π, fun h => e.property ((Sym2.isDiag_map π.injective).1 h)⟩

/-- The edge permutation induced by a permutation of the vertex labels. -/
def edgePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun := permuteEdge π
  invFun := permuteEdge π.symm
  left_inv e := by
    apply Subtype.ext
    change (e.val.map π).map π.symm = e.val
    rw [Sym2.map_map]
    simp
  right_inv e := by
    apply Subtype.ext
    change (e.val.map π.symm).map π = e.val
    rw [Sym2.map_map]
    simp

/-- Relabeling first by `π` and then by `σ` acts by the composite on edge coordinates. -/
theorem edge_perm_trans {n : ℕ} (π σ : Equiv.Perm (Fin n)) (e : Edge n) :
    edgePerm (π.trans σ) e = edgePerm σ (edgePerm π e) := by
  apply Subtype.ext
  change e.val.map (σ ∘ π) = (e.val.map π).map σ
  exact (Sym2.map_map e.val).symm

/-- Relabel the vertices of the graph, taking each edge bit from its inverse image. -/
def relabelGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : GraphInput n) : GraphInput n :=
  fun e => G (edgePerm π.symm e)

/-- Relabeling respects composition of vertex permutations. -/
theorem relabel_graph_trans {n : ℕ} (π σ : Equiv.Perm (Fin n)) (G : GraphInput n) :
    relabelGraph (π.trans σ) G = relabelGraph σ (relabelGraph π G) := by
  funext e
  change G (edgePerm (σ.symm.trans π.symm) e) =
    G (edgePerm π.symm (edgePerm σ.symm e))
  rw [edge_perm_trans]

/-- A Boolean predicate is invariant under every permutation of the vertex labels. -/
def RelabelInvariant {n : ℕ} (f : GraphInput n → Bool) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ∀ G, f (relabelGraph π G) = f G

/-- A nontrivial monotone graph property in the source's simple graph model. -/
structure SimpleMonotoneGraphProperty (n : ℕ) where
  eval : GraphInput n → Bool
  invariant : RelabelInvariant eval
  monotone : ∀ G H : GraphInput n,
    (∀ e, G e = true → H e = true) → eval G = true → eval H = true
  hasYes : ∃ G, eval G = true
  hasNo : ∃ G, eval G = false

/-- Index the simple graph's queryable edges by `Fin (n.choose 2)`. -/
noncomputable def edgeIndex (n : ℕ) : Edge n ≃ Fin (n.choose 2) :=
  (Fintype.equivFin (Edge n)).trans (finCongr (card_edge n))

/-- Encode an adjacency input by a Boolean vector with one coordinate for each edge. -/
noncomputable def encodeGraphInput (n : ℕ) : (Fin (n.choose 2) → Bool) ≃ GraphInput n where
  toFun x e := x (edgeIndex n e)
  invFun G i := G ((edgeIndex n).symm i)
  left_inv x := funext fun i => congrArg x ((edgeIndex n).apply_symm_apply i)
  right_inv G := funext fun e => congrArg G ((edgeIndex n).symm_apply_apply e)

/-- The source property as a total Boolean function on its adjacency queries. -/
noncomputable def SimpleMonotoneGraphProperty.queryFunction {n : ℕ}
    (P : SimpleMonotoneGraphProperty n) (x : Fin (n.choose 2) → Bool) : Bool :=
  P.eval (encodeGraphInput n x)

/-- Evaluating the query function on the encoding of a graph recovers the property value. -/
@[simp] theorem SimpleMonotoneGraphProperty.query_function_encode_symm {n : ℕ}
    (P : SimpleMonotoneGraphProperty n) (G : GraphInput n) :
    P.queryFunction ((encodeGraphInput n).symm G) = P.eval G := by
  rw [SimpleMonotoneGraphProperty.queryFunction, Equiv.apply_symm_apply]

/-- Relabeling the graph and then encoding it preserves the encoded query function's value. -/
theorem SimpleMonotoneGraphProperty.query_function_relabel {n : ℕ}
    (P : SimpleMonotoneGraphProperty n) (π : Equiv.Perm (Fin n))
    (x : Fin (n.choose 2) → Bool) :
    P.queryFunction ((encodeGraphInput n).symm (relabelGraph π (encodeGraphInput n x))) =
      P.queryFunction x := by
  rw [P.query_function_encode_symm]
  exact P.invariant π (encodeGraphInput n x)

/-- Adding edges in the encoded query domain preserves a true property value. -/
theorem SimpleMonotoneGraphProperty.query_function_monotone {n : ℕ}
    (P : SimpleMonotoneGraphProperty n) (x y : Fin (n.choose 2) → Bool)
    (hxy : ∀ i, x i = true → y i = true) (hx : P.queryFunction x = true) :
    P.queryFunction y = true :=
  P.monotone (encodeGraphInput n x) (encodeGraphInput n y)
    (fun e => hxy (edgeIndex n e)) hx

/-- The two possible property values are both attained on the encoded query domain. -/
theorem SimpleMonotoneGraphProperty.query_function_nontrivial {n : ℕ}
    (P : SimpleMonotoneGraphProperty n) :
    (∃ x, P.queryFunction x = true) ∧ (∃ x, P.queryFunction x = false) := by
  obtain ⟨G, hG⟩ := P.hasYes
  obtain ⟨H, hH⟩ := P.hasNo
  exact ⟨⟨(encodeGraphInput n).symm G, by simpa using hG⟩,
    ⟨(encodeGraphInput n).symm H, by simpa using hH⟩⟩

/-- Extend an adjacency input to all unordered pairs by giving diagonal pairs the value false. -/
def legacyGraphInput {n : ℕ} (G : GraphInput n) (e : Sym2 (Fin n)) : Bool :=
  if h : ¬e.IsDiag then G ⟨e, h⟩ else false

/-- Encoding an actual edge in the wider legacy domain preserves its bit. -/
@[simp] theorem legacy_graph_input_edge {n : ℕ} (G : GraphInput n) (e : Edge n) :
    legacyGraphInput G e.val = G e := by simp [legacyGraphInput, e.property]

/-- A specified-coordinate projection can be computed with one Boolean query. -/
theorem coordinate_projection_det_query_cost_le_one {I : Type} [Fintype I] [DecidableEq I]
    (i : I) : detQueryCost (fun x : I → Bool => x i) ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨BoolQueryTree.ask i (BoolQueryTree.halt false) (BoolQueryTree.halt true), ?_, ?_⟩
  · intro x
    cases hi : x i <;> simp [BoolQueryTree.Run, hi]
  · simp [BoolQueryTree.MaxQueries]

/-- The edge between the vertices labeled zero and one. -/
def edge01 : Edge 3 := ⟨s((0 : Fin 3), 1), by decide⟩

/-- The edge between the vertices labeled zero and two. -/
private def edge02 : Edge 3 := ⟨s((0 : Fin 3), 2), by decide⟩

/-- The legacy predicate that reads only the bit of the edge between zero and one. -/
def fixedEdgeProjection (G : Sym2 (Fin 3) → Bool) : Bool := G edge01.val

/-- The fixed-edge predicate satisfies the legacy monotonicity and nontriviality conditions. -/
theorem fixed_edge_projection_legacy :
    MonotoneGraphProperty fixedEdgeProjection := by
  exact ⟨fun _ _ h hG => h _ hG, ⟨fun _ => true, rfl⟩, ⟨fun _ => false, rfl⟩⟩

/-- Even with diagonal bits fixed to false, the fixed-edge predicate can change when the
vertices are relabeled. -/
theorem fixed_edge_projection_not_invariant :
    ¬ RelabelInvariant (fun G => fixedEdgeProjection (legacyGraphInput G)) := by
  intro hinvariant
  let G : GraphInput 3 := fun e => decide (e = edge01)
  let swap : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hswap : edgePerm swap.symm edge01 = edge02 := by
    apply Subtype.ext
    change Sym2.map (Equiv.swap (1 : Fin 3) 2).symm s((0 : Fin 3), 1) =
      s((0 : Fin 3), 2)
    rw [Equiv.symm_swap, Sym2.map_mk, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]
  have hne : edge02 ≠ edge01 := by decide
  have hr : (relabelGraph swap G) edge01 = false := by
    change decide (edgePerm swap.symm edge01 = edge01) = false
    simp [hswap, hne]
  have hG : G edge01 = true := by simp [G]
  have hi := hinvariant swap G
  simp only [fixedEdgeProjection, legacy_graph_input_edge, hr, hG] at hi
  exact Bool.false_ne_true hi

/-- The counterexample to relabeling invariance needs only one query. -/
theorem fixed_edge_projection_det_query_cost_le_one : detQueryCost fixedEdgeProjection ≤ 1 :=
  coordinate_projection_det_query_cost_le_one edge01.val

end Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
