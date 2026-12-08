/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.UnitaryDigraph.MainResults.Defs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Strong connectivity and irreducibility of adjacency matrices

The proof of Proposition 1 in [Severini2003] identifies strongly connected
digraphs with irreducible adjacency matrices. The standing condition that
every vertex has an outgoing neighbor supplies a positive-length path from
a vertex to itself. This reconciles reflexive graph reachability with the
matrix criterion, which requires positive-length paths even on the diagonal.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph

namespace Qatlib.Papers.UnitaryDigraph.MainResults.MatrixConnectivity

/-- The zero-one adjacency matrix indexed by the given vertices. -/
def adjacencyMatrix {V : Type} (D : Digraph V) [DecidableRel D.Adj] : Matrix V V ℤ :=
  Matrix.of fun i j => if D.Adj i j then 1 else 0

/-- Having no sinks makes strong graph reachability equivalent to
irreducibility of the actual zero-one adjacency matrix. -/
theorem adjacency_irreducible_iff {V : Type} (D : Digraph V) [DecidableRel D.Adj]
    (outgoing : ∀ v, (D.outNbrs v).Nonempty) :
    (adjacencyMatrix D).IsIrreducible ↔ StronglyConnected D := by
  let : Quiver V := (adjacencyMatrix D).toQuiver
  have positive (i j : V) : 0 < adjacencyMatrix D i j ↔ D.Adj i j := by
    change 0 < (if D.Adj i j then 1 else 0) ↔ D.Adj i j
    by_cases edge : D.Adj i j <;> simp [edge]
  have path_of_reachable {u v : V} (h : Reachable D u v) : Nonempty (Quiver.Path u v) := by
    induction h with
    | refl => exact ⟨.nil⟩
    | tail _ edge previous =>
        obtain ⟨path⟩ := previous
        exact ⟨path.cons (PLift.up ((positive _ _).mpr edge))⟩
  have reachable_of_path {u v : V} (path : Quiver.Path u v) : Reachable D u v := by
    induction path with
    | nil => exact .refl
    | cons _ edge previous => exact previous.tail ((positive _ _).mp edge.down)
  constructor
  · intro h u v
    obtain ⟨path, _⟩ := h.connected u v
    exact reachable_of_path path
  · intro h
    have nonnegative (i j : V) : 0 ≤ adjacencyMatrix D i j := by
      change 0 ≤ (if D.Adj i j then 1 else 0)
      split <;> decide
    refine ⟨nonnegative, fun u v => ?_⟩
    obtain ⟨w, hw⟩ := outgoing u
    let first : Quiver.Path u w :=
      Quiver.Path.nil.cons (PLift.up ((positive _ _).mpr (mem_outNbrs.mp hw)))
    obtain ⟨rest⟩ := path_of_reachable (h w v)
    refine ⟨first.comp rest, ?_⟩
    rw [Quiver.Path.length_comp]
    change 0 < 1 + rest.length
    omega

end Qatlib.Papers.UnitaryDigraph.MainResults.MatrixConnectivity
