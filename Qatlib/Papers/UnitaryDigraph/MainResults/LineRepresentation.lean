/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.LineDigraph.Theorem2

/-!
# Line digraphs of directed multigraphs

In [Severini2003], Theorem 2(i)–(ii), the vertices of a line digraph are arcs of the
root. Source and target maps on a primitive arc type allow loops and parallel arcs.
The line neighborhoods are fibers of these maps, so their cardinalities count
distinct arc occurrences. Their endpoint images give the corresponding sets of
distinct neighboring root vertices.

A finite specular digraph is represented on its own vertex type by using the
nonempty outgoing neighborhoods as blocks. Separate source and sink vertices
handle empty columns and rows.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph

namespace Qatlib.Papers.UnitaryDigraph.MainResults

/-- The line digraph on a primitive arc type. Distinct arcs may have the same endpoints. -/
def lineOfArcs {V E : Type} (src dst : E → V) : Digraph E :=
  ⟨fun a b => dst a = src b⟩

/-- The outgoing line neighbors are the root arcs leaving the current arc's target. -/
theorem line_of_arcs_out_nbrs {V E : Type} (src dst : E → V) (a : E) :
    (lineOfArcs src dst).outNbrs a = {b : E | src b = dst a} := by
  rw [outNbrs_eq]
  ext b
  exact eq_comm

/-- The incoming line neighbors are the root arcs entering the current arc's source. -/
theorem line_of_arcs_in_nbrs {V E : Type} (src dst : E → V) (a : E) :
    (lineOfArcs src dst).inNbrs a = {b : E | dst b = src a} := by
  rw [inNbrs_eq]
  rfl

/-- The outgoing line degree counts every root arc leaving the current target. -/
theorem line_of_arcs_out_degree {V E : Type} (src dst : E → V) (a : E) :
    ((lineOfArcs src dst).outNbrs a).ncard = Nat.card {b : E // src b = dst a} := by
  rw [line_of_arcs_out_nbrs]
  rfl

/-- The incoming line degree counts every root arc entering the current source. -/
theorem line_of_arcs_in_degree {V E : Type} (src dst : E → V) (a : E) :
    ((lineOfArcs src dst).inNbrs a).ncard = Nat.card {b : E // dst b = src a} := by
  rw [line_of_arcs_in_nbrs]
  rfl

/-- Projecting outgoing line neighbors to their targets forgets only the arc multiplicities. -/
theorem line_of_arcs_out_endpoint_image {V E : Type} (src dst : E → V) (a : E) :
    dst '' (lineOfArcs src dst).outNbrs a =
      {v : V | ∃ b : E, src b = dst a ∧ dst b = v} := by
  rw [line_of_arcs_out_nbrs]
  rfl

/-- Projecting incoming line neighbors to their sources forgets only the arc multiplicities. -/
theorem line_of_arcs_in_endpoint_image {V E : Type} (src dst : E → V) (a : E) :
    src '' (lineOfArcs src dst).inNbrs a =
      {v : V | ∃ b : E, dst b = src a ∧ src b = v} := by
  rw [line_of_arcs_in_nbrs]
  rfl

/-- A shared successor determines the common target, and a shared predecessor determines
the common source. This gives specularity for every directed multigraph line digraph. -/
theorem line_of_arcs_specular {V E : Type} (src dst : E → V) :
    Specular (lineOfArcs src dst) := by
  constructor
  · intro a b _ hab
    rw [line_of_arcs_out_nbrs, line_of_arcs_out_nbrs] at hab ⊢
    obtain ⟨c, ha, hb⟩ := hab
    change src c = dst a at ha
    change src c = dst b at hb
    rw [ha.symm.trans hb]
  · intro a b _ hab
    rw [line_of_arcs_in_nbrs, line_of_arcs_in_nbrs] at hab ⊢
    obtain ⟨c, ha, hb⟩ := hab
    change dst c = src a at ha
    change dst c = src b at hb
    rw [ha.symm.trans hb]

/-- A finite specular digraph admits a finite directed multigraph root whose primitive arc
type is exactly the vertex type of the line digraph. Empty outgoing neighborhoods go to
a sink, and empty incoming neighborhoods come from a separate source. -/
theorem finite_arc_representation_of_specular {X : Type} [Finite X] (D : Digraph X)
    (hs : Specular D) :
    ∃ V : Type, Finite V ∧ ∃ src dst : X → V, ∀ a b, D.Adj a b ↔ dst a = src b := by
  classical
  let row : {i : X // (D.outNbrs i).Nonempty} → Set X := fun i => D.outNbrs i.1
  let Block := Set.range row
  let block (i : X) (hi : (D.outNbrs i).Nonempty) : Block :=
    ⟨D.outNbrs i, ⟨⟨i, hi⟩, rfl⟩⟩
  let _ : Finite Block := Finite.of_surjective (fun i => ⟨row i, Set.mem_range_self i⟩) (by
    rintro ⟨s, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩)
  let dst (i : X) : Bool ⊕ Block :=
    if hi : (D.outNbrs i).Nonempty then Sum.inr (block i hi) else Sum.inl false
  let src (j : X) : Bool ⊕ Block :=
    if hj : (D.inNbrs j).Nonempty then
      Sum.inr (block (Classical.choose hj) ⟨j, mem_outNbrs.mpr
        (mem_inNbrs.mp (Classical.choose_spec hj))⟩)
    else Sum.inl true
  refine ⟨Bool ⊕ Block, inferInstance, src, dst, ?_⟩
  intro i j
  by_cases hi : (D.outNbrs i).Nonempty
  · by_cases hj : (D.inNbrs j).Nonempty
    · have hjp : D.Adj (Classical.choose hj) j := mem_inNbrs.mp (Classical.choose_spec hj)
      have hblock : D.Adj i j ↔ D.outNbrs i = D.outNbrs (Classical.choose hj) := by
        constructor
        · intro hij
          by_cases heq : i = Classical.choose hj
          · rw [heq]
          · exact hs.1 i (Classical.choose hj) heq
              ⟨j, mem_outNbrs.mpr hij, mem_outNbrs.mpr hjp⟩
        · intro h
          apply mem_outNbrs.mp
          rw [h]
          exact mem_outNbrs.mpr hjp
      have hblockId :
          D.Adj i j ↔ block i hi = block (Classical.choose hj) ⟨j, mem_outNbrs.mpr hjp⟩ :=
        hblock.trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simpa [dst, src, hi, hj] using hblockId
    · have hno : ¬ D.Adj i j := fun h => hj ⟨i, mem_inNbrs.mpr h⟩
      simp [dst, src, hi, hj, hno]
  · have hno : ¬ D.Adj i j := fun h => hi ⟨j, mem_outNbrs.mpr h⟩
    by_cases hj : (D.inNbrs j).Nonempty <;> simp [dst, src, hi, hj, hno]

/-- Specularity is equivalent to a finite arc representation on the given vertex type. -/
theorem specular_iff_finite_arc_representation {X : Type} [Finite X] (D : Digraph X) :
    Specular D ↔
      ∃ V : Type, Finite V ∧ ∃ src dst : X → V, ∀ a b, D.Adj a b ↔ dst a = src b := by
  refine ⟨finite_arc_representation_of_specular D, ?_⟩
  rintro ⟨V, _, src, dst, h⟩
  exact Qatlib.Papers.UnitaryDigraph.MainResults.LineDigraph.specular_of_isomorphic
    ⟨Equiv.refl X, h⟩ (line_of_arcs_specular src dst)

/-- Theorem 2(ii) in its isomorphism form, with independent finite vertex and arc types
for the root multigraph. -/
theorem specular_iff_finite_multigraph_line {X : Type} [Finite X] (D : Digraph X) :
    Specular D ↔ ∃ V E : Type, Finite V ∧ Finite E ∧
      ∃ src dst : E → V, Isomorphic D (lineOfArcs src dst) := by
  constructor
  · intro hs
    obtain ⟨V, hV, src, dst, h⟩ := finite_arc_representation_of_specular D hs
    exact ⟨V, X, hV, inferInstance, src, dst, Equiv.refl X, h⟩
  · rintro ⟨_, _, _, _, src, dst, h⟩
    exact Qatlib.Papers.UnitaryDigraph.MainResults.LineDigraph.specular_of_isomorphic h
      (line_of_arcs_specular src dst)

end Qatlib.Papers.UnitaryDigraph.MainResults
