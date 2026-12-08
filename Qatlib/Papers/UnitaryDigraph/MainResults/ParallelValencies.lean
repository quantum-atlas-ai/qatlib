/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary
public import Qatlib.Papers.UnitaryDigraph.MainResults.MatrixConnectivity
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Distinct-neighbor valencies and labeled arc counts

[Severini2003], Section 1 allows multiple arcs, while Section 2 defines the
valencies by the cardinalities of sets of neighboring vertices. Two strongly
connected examples separate this reading of Eulerian balance from the actual
arc balance that characterizes unitary line digraphs in Theorem 3. The
single-successor line case is made precise as an adjacency-preserving
relabeling between root vertices and arc identities. In the same labeling the
two integer adjacency matrices equal the matrix of a vertex permutation.

For Theorem 2(ii), the one-vertex multigraph with two loops has specular
support. If an isomorphism is required to preserve the number of individual
arcs, it cannot be the line digraph of any root, since the line construction
has exactly one arc for each composable ordered pair.

[Fixed arXiv version](https://arxiv.org/pdf/math/0205187v2)
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary
open Qatlib.Papers.UnitaryDigraph.MainResults.MatrixConnectivity

namespace Qatlib.Papers.UnitaryDigraph.MainResults.ParallelValencies

/-- The support digraph of a labeled multigraph records whether at least one arc connects the
given endpoints. -/
def arcSupport {V E : Type} (src dst : E → V) : Digraph V :=
  ⟨fun u v => ∃ e, src e = u ∧ dst e = v⟩

/-- One successor in the line makes the source map bijective over a root with no sources. -/
private theorem source_bijective {V E : Type} (src dst : E → V)
    (no_sources : Function.Surjective dst)
    (one : ∀ a, ((lineOfArcs src dst).outNbrs a).ncard = 1) :
    Function.Bijective src := by
  have fibers (v : V) : ∃ a : {a : E // src a = v}, ∀ b : {a : E // src a = v}, b = a := by
    obtain ⟨a, ha⟩ := no_sources v
    have count := one a
    rw [line_of_arcs_out_degree, ha] at count
    exact Nat.card_eq_one_iff_exists.mp count
  constructor
  · intro a b hab
    obtain ⟨w, only⟩ := fibers (src b)
    exact congrArg Subtype.val ((only ⟨a, hab⟩).trans (only ⟨b, rfl⟩).symm)
  · intro v
    obtain ⟨w, _⟩ := fibers v
    exact ⟨w, w.property⟩

/-- If the root has no sources and every line vertex has exactly one outgoing
neighbor, the unique outgoing arc at each root vertex gives the isomorphism
used in the singleton case of [Severini2003], Theorem 3. -/
theorem line_isomorphic_of_one_successor {V E : Type} (src dst : E → V)
    (no_sources : Function.Surjective dst)
    (one : ∀ a, ((lineOfArcs src dst).outNbrs a).ncard = 1) :
    Isomorphic (arcSupport src dst) (lineOfArcs src dst) := by
  let e := Equiv.ofBijective src (source_bijective src dst no_sources one)
  refine ⟨e.symm, fun u v => ?_⟩
  change (∃ a, e a = u ∧ dst a = v) ↔ dst (e.symm u) = e (e.symm v)
  rw [e.apply_symm_apply]
  constructor
  · rintro ⟨a, first, last⟩
    have ha := e.injective (first.trans (e.apply_symm_apply u).symm)
    rw [← ha]
    exact last
  · intro adjacent
    exact ⟨e.symm u, e.apply_symm_apply u, adjacent⟩

/-- In the singleton case of the line-digraph proof, the root adjacency
is exactly the graph of a permutation of the original vertex set. -/
theorem permutation_support_of_one_successor {V E : Type} [Finite V]
    (src dst : E → V) (no_sources : Function.Surjective dst)
    (one : ∀ a, ((lineOfArcs src dst).outNbrs a).ncard = 1) :
    ∃ σ : Equiv.Perm V, ∀ u v, (arcSupport src dst).Adj u v ↔ σ u = v := by
  let e := Equiv.ofBijective src (source_bijective src dst no_sources one)
  let f : V → V := dst ∘ e.symm
  have onto : Function.Surjective f := no_sources.comp e.symm.surjective
  let perm := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  refine ⟨perm, fun u v => ?_⟩
  change (∃ a, e a = u ∧ dst a = v) ↔ dst (e.symm u) = v
  constructor
  · rintro ⟨a, first, last⟩
    have ha := e.injective (first.trans (e.apply_symm_apply u).symm)
    rw [← ha]
    exact last
  · intro adjacent
    exact ⟨e.symm u, e.apply_symm_apply u, adjacent⟩

/-- In the singleton case, the two adjacency matrices agree after reindexing
by arc identity, and the resulting root matrix is a permutation matrix. -/
theorem adjacency_matrices_as_permutation {V E : Type} [Finite V] [DecidableEq V]
    (src dst : E → V) [DecidableRel (arcSupport src dst).Adj]
    [DecidableRel (lineOfArcs src dst).Adj]
    (no_sources : Function.Surjective dst)
    (one : ∀ a, ((lineOfArcs src dst).outNbrs a).ncard = 1) :
    ∃ (e : V ≃ E) (σ : Equiv.Perm V),
      adjacencyMatrix (arcSupport src dst) =
        (adjacencyMatrix (lineOfArcs src dst)).submatrix e e ∧
      adjacencyMatrix (arcSupport src dst) = σ.permMatrix ℤ := by
  obtain ⟨e, iso⟩ := line_isomorphic_of_one_successor src dst no_sources one
  obtain ⟨σ, perm⟩ := permutation_support_of_one_successor src dst no_sources one
  refine ⟨e, σ, ?_, ?_⟩
  · ext u v
    simp only [adjacencyMatrix, Matrix.of_apply, Matrix.submatrix_apply, iso]
  · ext u v
    change (if (arcSupport src dst).Adj u v then (1 : ℤ) else 0) =
      (if v ∈ σ.toPEquiv u then (1 : ℤ) else 0)
    have entries : (arcSupport src dst).Adj u v ↔ v ∈ σ.toPEquiv u := by
      simpa only [Equiv.toPEquiv_apply, Option.mem_some_iff] using perm u v
    by_cases present : (arcSupport src dst).Adj u v
    · simp only [ite_eq_left present, ite_eq_left (entries.mp present)]
    · simp only [ite_eq_right present, ite_eq_right (fun h => present (entries.mpr h))]

/-- The cardinality of a decidable finite subset is the cardinality of its filtered universe. -/
private theorem ncard_setOf_eq_card_filter {V : Type} [Fintype V]
    (p : V → Prop) [DecidablePred p] :
    ({a | p a} : Set V).ncard = (Finset.univ.filter p).card := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Incoming distinct-neighbor valency counts the vertices with at least one arc to the target. -/
private theorem in_ncard_arcSupport {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (v : V) :
    ((arcSupport src dst).inNbrs v).ncard =
      (Finset.univ.filter (fun u => ∃ e, src e = u ∧ dst e = v)).card := by
  rw [Digraph.inNbrs_eq]
  exact ncard_setOf_eq_card_filter (fun u => ∃ e, src e = u ∧ dst e = v)

/-- Outgoing distinct-neighbor valency counts the vertices with at least one arc from the source. -/
private theorem out_ncard_arcSupport {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (v : V) :
    ((arcSupport src dst).outNbrs v).ncard =
      (Finset.univ.filter (fun u => ∃ e, src e = v ∧ dst e = u)).card := by
  rw [Digraph.outNbrs_eq]
  exact ncard_setOf_eq_card_filter (fun u => ∃ e, src e = v ∧ dst e = u)

/-- If each vertex has an entering and a leaving arc, its support has no source or sink. -/
private theorem arcSupport_in_out_nonempty {V E : Type} (src dst : E → V)
    (h : ∀ v, (∃ e, dst e = v) ∧ (∃ e, src e = v)) :
    ∀ v, ((arcSupport src dst).inNbrs v).Nonempty ∧ ((arcSupport src dst).outNbrs v).Nonempty := by
  intro v
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h v
  exact ⟨⟨src a, Digraph.mem_inNbrs.mpr ⟨a, rfl, ha⟩⟩,
    ⟨dst b, Digraph.mem_outNbrs.mpr ⟨b, hb, rfl⟩⟩⟩

/-- Sources for the two parallel arcs from zero to one and the single reverse arc. -/
def twoVertexSrc : Fin 3 → Fin 2 := ![0, 0, 1]

/-- Targets for the two parallel arcs from zero to one and the single reverse arc. -/
def twoVertexDst : Fin 3 → Fin 2 := ![1, 1, 0]

/-- At vertex zero there is one entering arc and there are two leaving arcs. -/
theorem two_vertex_in_out_arc_counts :
    Nat.card {e : Fin 3 // twoVertexDst e = 0} = 1 ∧
      Nat.card {e : Fin 3 // twoVertexSrc e = 0} = 2 := by
  constructor <;> rw [Nat.card_eq_fintype_card, Fintype.card_subtype] <;> decide

/-- A strongly connected support with no source or sink and equal distinct-neighbor valencies
can have a nonunitary line digraph when the root has parallel arcs. -/
theorem two_vertex_neighbor_balance_counterexample :
    StronglyConnected (arcSupport twoVertexSrc twoVertexDst) ∧
    (∀ v, ((arcSupport twoVertexSrc twoVertexDst).inNbrs v).Nonempty ∧
      ((arcSupport twoVertexSrc twoVertexDst).outNbrs v).Nonempty) ∧
    Eulerian (arcSupport twoVertexSrc twoVertexDst) ∧
    ¬ IsUnitaryDigraph (lineOfArcs twoVertexSrc twoVertexDst) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨2, rfl, rfl⟩
    · exact Relation.ReflTransGen.refl
  · apply arcSupport_in_out_nonempty
    intro v
    fin_cases v <;> decide
  · intro v
    fin_cases v <;>
      rw [in_ncard_arcSupport, out_ncard_arcSupport] <;> decide
  · intro h
    have h0 := arc_degree_balance_of_unitary_lineOfArcs twoVertexSrc twoVertexDst h 0
    rw [two_vertex_in_out_arc_counts.1, two_vertex_in_out_arc_counts.2] at h0
    exact (by decide : (1 : ℕ) ≠ 2) h0

/-- Sources for two arcs from zero to one and one each from one to zero, one to two, and two
to zero. -/
def threeVertexSrc : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

/-- Targets for two arcs from zero to one and one each from one to zero, one to two, and two
to zero. -/
def threeVertexDst : Fin 5 → Fin 3 := ![1, 1, 0, 2, 0]

/-- The three-vertex multigraph has equal entering and leaving arc counts at every vertex. -/
theorem three_vertex_arc_balance (v : Fin 3) :
    Nat.card {e : Fin 5 // threeVertexDst e = v} =
      Nat.card {e : Fin 5 // threeVertexSrc e = v} := by
  fin_cases v <;>
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype] <;> decide

/-- Vertex zero has two distinct incoming neighbors and one distinct outgoing neighbor. -/
theorem three_vertex_in_out_neighbor_counts :
    ((arcSupport threeVertexSrc threeVertexDst).inNbrs 0).ncard = 2 ∧
      ((arcSupport threeVertexSrc threeVertexDst).outNbrs 0).ncard = 1 := by
  constructor
  · rw [in_ncard_arcSupport]
    decide
  · rw [out_ncard_arcSupport]
    decide

/-- A strongly connected root with no source or sink may have a unitary line digraph and
unequal distinct-neighbor valencies. -/
theorem three_vertex_neighbor_balance_counterexample :
    StronglyConnected (arcSupport threeVertexSrc threeVertexDst) ∧
    (∀ v, ((arcSupport threeVertexSrc threeVertexDst).inNbrs v).Nonempty ∧
      ((arcSupport threeVertexSrc threeVertexDst).outNbrs v).Nonempty) ∧
    ¬ Eulerian (arcSupport threeVertexSrc threeVertexDst) ∧
    IsUnitaryDigraph (lineOfArcs threeVertexSrc threeVertexDst) := by
  refine ⟨?_, ?_, ?_, isUnitaryDigraph_lineOfArcs_of_arc_degree_balance _ _ three_vertex_arc_balance⟩
  · intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, rfl, rfl⟩
    · have h : Reachable (arcSupport threeVertexSrc threeVertexDst) 0 1 :=
        Relation.ReflTransGen.single ⟨0, rfl, rfl⟩
      exact h.tail ⟨3, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨2, rfl, rfl⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨3, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨4, rfl, rfl⟩
    · have h : Reachable (arcSupport threeVertexSrc threeVertexDst) 2 0 :=
        Relation.ReflTransGen.single ⟨4, rfl, rfl⟩
      exact h.tail ⟨0, rfl, rfl⟩
    · exact Relation.ReflTransGen.refl
  · apply arcSupport_in_out_nonempty
    intro v
    fin_cases v <;> decide
  · intro h
    have h0 := h 0
    rw [three_vertex_in_out_neighbor_counts.1, three_vertex_in_out_neighbor_counts.2] at h0
    exact (by decide : (2 : ℕ) ≠ 1) h0

/-- Both ends of each of the two distinct loop labels are the sole vertex. -/
def parallelLoopEndpoint : Bool → Unit := fun _ => ()

/-- The support of the one-vertex two-loop multigraph is specular. -/
theorem parallel_loops_support_specular :
    Specular (arcSupport parallelLoopEndpoint parallelLoopEndpoint) := by
  constructor <;> intro i j hij <;> exact (hij (Subsingleton.elim i j)).elim

/-- No line digraph has both the vertex type and the arc type of the two-parallel-loop
multigraph up to equivalence. In particular it cannot preserve its arc multiplicity. -/
theorem parallel_loops_not_multiplicity_preserving_line {V E : Type} (src dst : E → V) :
    ¬ Nonempty ((Unit ≃ E) × (Bool ≃ Arc (lineOfArcs src dst))) := by
  rintro ⟨⟨vertices, arcs⟩⟩
  have vertex_eq (a b : E) : a = b := vertices.symm.injective (Subsingleton.elim _ _)
  have h : arcs false = arcs true := by
    apply Subtype.ext
    exact Prod.ext (vertex_eq _ _) (vertex_eq _ _)
  exact (by decide : false ≠ true) (arcs.injective h)

end Qatlib.Papers.UnitaryDigraph.MainResults.ParallelValencies
