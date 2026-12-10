/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Boundary parity for erased edges

[UnionFind17], Lemma 1, characterizes the syndromes supported by a connected
cluster of erased qubits. Edges carry binary coefficients and the syndrome
at a vertex sums the incident coefficients in characteristic two.
Connectivity supplies the paths used to realize each even syndrome.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.UnionFind17.MainResults

/-- The permitted erased edges, with a pair of endpoints for every edge. -/
structure ErasedEdges (V E : Type*) where
  /-- One endpoint of each erased edge. -/
  left : E → V
  /-- The other endpoint of each erased edge. -/
  right : E → V

namespace ErasedEdges

variable {V E : Type*}

/-- The connectivity graph of the permitted erased edges. -/
def graph (g : ErasedEdges V E) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e, g.left e = u ∧ g.right e = v

/-- The graph formed by the permitted edges that have already grown. -/
def activeGraph (g : ErasedEdges V E) (active : Finset E) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ active, g.left e = u ∧ g.right e = v

variable [Fintype E] [DecidableEq V]

/-- A single syndrome bit at a vertex. -/
def vertexBit (v : V) : V → ZMod 2 := Pi.single v 1

/-- The parity-check boundary map on binary edge chains. -/
def boundary (g : ErasedEdges V E) : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  ∑ e, (LinearMap.proj e).smulRight (vertexBit (g.left e) + vertexBit (g.right e))

/-- The syndrome of one flipped edge consists of its two endpoint bits. -/
theorem boundary_single [DecidableEq E] (g : ErasedEdges V E) (e : E) :
    g.boundary (Pi.single e 1) = vertexBit (g.left e) + vertexBit (g.right e) := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

omit [DecidableEq V] in
/-- The sum of a binary vertex vector with itself is zero. -/
private theorem vertex_parity_cancel (x : V → ZMod 2) : x + x = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero (x v)

/-- A walk in the active graph realizes its endpoint syndrome using only active edges. -/
theorem walk_has_supported_boundary (g : ErasedEdges V E) (active : Finset E) {u v : V}
    (p : (g.activeGraph active).Walk u v) :
    ∃ x : E → ZMod 2, (∀ e ∉ active, x e = 0) ∧
      g.boundary x = vertexBit u + vertexBit v := by
  classical
  induction p with
  | nil =>
    exact ⟨0, fun _ _ => rfl, by rw [map_zero, vertex_parity_cancel]⟩
  | @cons u w v a p ih =>
    obtain ⟨x, hsx, hx⟩ := ih
    have hedge : ∃ e ∈ active, vertexBit (g.left e) + vertexBit (g.right e) =
        vertexBit u + vertexBit w := by
      rcases (SimpleGraph.fromRel_adj _ _ _).mp a with ⟨_, ⟨e, hm, he, hf⟩ | ⟨e, hm, he, hf⟩⟩
      · exact ⟨e, hm, by simp [he, hf]⟩
      · exact ⟨e, hm, by simp [he, hf, add_comm]⟩
    obtain ⟨e, hm, he⟩ := hedge
    refine ⟨Pi.single e 1 + x, ?_, ?_⟩
    · intro f hf
      have hne : f ≠ e := by
        rintro rfl
        exact hf hm
      simp [Pi.single_eq_of_ne hne, hsx f hf]
    · rw [map_add, boundary_single, he, hx, add_assoc,
        ← add_assoc (vertexBit w) (vertexBit w), vertex_parity_cancel, zero_add]

/-- An erased-edge walk gives a binary chain realizing precisely its endpoint syndrome. -/
theorem walk_has_endpoint_boundary (g : ErasedEdges V E) {u v : V}
    (p : g.graph.Walk u v) :
    ∃ x : E → ZMod 2, g.boundary x = vertexBit u + vertexBit v := by
  have hg : g.graph = g.activeGraph Finset.univ := by
    ext a b
    simp [graph, activeGraph]
  obtain ⟨x, _, hx⟩ := g.walk_has_supported_boundary Finset.univ (hg ▸ p)
  exact ⟨x, hx⟩

/-- The binary syndrome indicator of a finite set of vertices. -/
def syndrome (s : Finset V) (v : V) : ZMod 2 := if v ∈ s then 1 else 0

/-- Summing the syndrome on a region counts exactly the flipped edges crossing its boundary. -/
theorem boundary_sum_region (g : ErasedEdges V E) (x : E → ZMod 2) (s : Finset V) :
    ∑ v ∈ s, g.boundary x v =
      ∑ e, if (g.left e ∈ s) ↔ (g.right e ∈ s) then 0 else x e := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum]
  simp only [Pi.add_apply, Finset.sum_add_distrib, vertexBit, Pi.single_apply, Finset.sum_ite_eq']
  by_cases hl : g.left e ∈ s <;> by_cases hr : g.right e ∈ s <;>
    simp [hl, hr, CharTwo.add_self_eq_zero]

/-- Every edge-chain syndrome has even total parity. -/
theorem boundary_sum_zero [Fintype V] (g : ErasedEdges V E) (x : E → ZMod 2) :
    ∑ v, g.boundary x v = 0 := by
  simpa using g.boundary_sum_region x Finset.univ

/-- An odd syndrome within a region certifies a flipped edge with exactly one endpoint inside. -/
theorem exists_flipped_crossing (g : ErasedEdges V E) (x : E → ZMod 2) (s : Finset V)
    (hodd : ∑ v ∈ s, g.boundary x v ≠ 0) :
    ∃ e, ¬ ((g.left e ∈ s) ↔ (g.right e ∈ s)) ∧ x e ≠ 0 := by
  apply Classical.byContradiction
  intro hnone
  apply hodd
  rw [boundary_sum_region]
  apply Finset.sum_eq_zero
  intro e _
  split
  · rfl
  · rename_i hcross
    apply Classical.byContradiction
    intro herror
    exact hnone ⟨e, hcross, herror⟩

/-- A connected erasure cluster realizes exactly the finite syndromes of even cardinality. -/
theorem connected_erasure_syndrome_iff_even [Fintype V] (g : ErasedEdges V E)
    (hg : g.graph.Connected) (s : Finset V) :
    (∃ x : E → ZMod 2, g.boundary x = syndrome s) ↔ Even s.card := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    apply ZMod.natCast_eq_zero_iff_even.mp
    have hsum := g.boundary_sum_zero x
    rw [hx] at hsum
    simpa [syndrome, ← Finset.sum_filter] using hsum
  · intro heven
    obtain ⟨root⟩ := hg.nonempty
    have hreach (w : V) : ∃ x : E → ZMod 2, g.boundary x = vertexBit root + vertexBit w :=
      g.walk_has_endpoint_boundary (hg root w).some
    choose x hx using hreach
    refine ⟨∑ w ∈ s, x w, ?_⟩
    rw [map_sum]
    simp_rw [hx, Finset.sum_add_distrib, Finset.sum_const]
    have hroot : s.card • vertexBit root = 0 := by
      funext v
      change s.card • vertexBit root v = 0
      rw [nsmul_eq_mul, heven.natCast_zmod_two, zero_mul]
    rw [hroot, zero_add]
    funext v
    simp [syndrome, vertexBit, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]

end ErasedEdges

end Qatlib.Papers.UnionFind17.MainResults
