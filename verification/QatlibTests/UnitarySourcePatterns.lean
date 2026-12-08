/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.UnitaryDigraph.MainResults.RotatedDiagonal
import Qatlib.Papers.UnitaryDigraph.MainResults.RegularSupport
import Qatlib.Papers.UnitaryDigraph.MainResults.ParallelValencies
import Qatlib.Papers.UnitaryDigraph.MainResults.MatrixConnectivity
import Qatlib.Papers.UnitaryDigraph.MainResults.SpecularDirections
import Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary

/-!
# Consumers for finite graph patterns

The zero diagonal and nonzero-count cases exercise both sides of the
source's cyclic pattern. The regular-graph check keeps row and column
permutations independent. The final cases exercise the two specular
neighborhood conditions, the singleton line-digraph proof, and the exact
number of other rows sharing a line vertex's outgoing neighborhood.
-/

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.RotatedDiagonal
open Qatlib.Papers.UnitaryDigraph.MainResults
open Qatlib.Papers.UnitaryDigraph.MainResults.RegularSupport
open Qatlib.Papers.UnitaryDigraph.MainResults.ParallelValencies
open Qatlib.Papers.UnitaryDigraph.MainResults.MatrixConnectivity
open Qatlib.Papers.UnitaryDigraph.MainResults.SpecularDirections

namespace QatlibTests.UnitarySourcePatterns

example (n : ℕ) :
    IsUnitaryDigraph (permutationWithLoops (finRotate (n + 3)) fun _ => False) :=
  unitary_without_loops _ _ fun _ => not_false

example {n : ℕ} (loops : Fin (n + 3) → Prop)
    (count : Nat.card {p : Fin (n + 3) × Fin (n + 3) //
      (permutationWithLoops (finRotate (n + 3)) loops).Adj p.1 p.2} = 2 * ((n + 3) - 1)) :
    ¬ Quadrangular (permutationWithLoops (finRotate (n + 3)) loops) :=
  not_quadrangular_of_arc_count loops count

example {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (positive : 0 < k)
    (disconnected : ∃ u v, ¬ G.Reachable u v) (D : Digraph W)
    (e : PermEquivalentTo D (⟨G.Adj⟩ : Digraph V)) :
    IsUnitaryDigraph D ↔ k = 1 ∨ 3 ≤ k :=
  permuted_disconnected_unitary_iff h positive disconnected D e

example {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) (positive : 0 < n) :
    k * (k - ℓ - 1) = (n - k - 1) * μ :=
  SimpleGraph.IsSRGWith.param_eq G h positive

example {V E : Type} (src dst : E → V) (no_sources : Function.Surjective dst)
    (one : ∀ a, ((lineOfArcs src dst).outNbrs a).ncard = 1) :
    Isomorphic (arcSupport src dst) (lineOfArcs src dst) :=
  line_isomorphic_of_one_successor src dst no_sources one

example {V : Type} (D : Digraph V) [DecidableRel D.Adj]
    (outgoing : ∀ i, (D.outNbrs i).Nonempty) :
    (adjacencyMatrix D).IsIrreducible ↔ StronglyConnected D :=
  adjacency_irreducible_iff D outgoing

example {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (regular : G.IsSRGWith n k ℓ μ) (degree_pos : 0 < k)
    (disconnected : ∃ u v, ¬ G.Reachable u v)
    (strong : StronglyQuadrangular (⟨G.Adj⟩ : Digraph V)) (D : Digraph W)
    (reindexed : PermEquivalentTo D (⟨G.Adj⟩ : Digraph V)) :
    IsUnitaryDigraph D :=
  strongly_regular_remark_six regular degree_pos disconnected strong D reindexed

example {V : Type} (D : Digraph V)
    (rows : ∀ i j, i ≠ j → (D.outNbrs i ∩ D.outNbrs j).Nonempty → D.outNbrs i = D.outNbrs j) :
    Specular D :=
  (specular_iff_outgoing D).mpr rows

example {V : Type} (D : Digraph V)
    (cols : ∀ i j, i ≠ j → (D.inNbrs i ∩ D.inNbrs j).Nonempty → D.inNbrs i = D.inNbrs j) :
    Specular D :=
  (specular_iff_incoming D).mpr cols

example {V E : Type} [Finite V] (src dst : E → V)
    (no_sources : Function.Surjective dst)
    (one : ∀ a, ((lineOfArcs src dst).outNbrs a).ncard = 1) :
    ∃ σ : Equiv.Perm V, ∀ u v, (arcSupport src dst).Adj u v ↔ σ u = v :=
  permutation_support_of_one_successor src dst no_sources one

example {V E : Type} [Finite V] [DecidableEq V]
    (src dst : E → V) [DecidableRel (arcSupport src dst).Adj]
    [DecidableRel (lineOfArcs src dst).Adj]
    (no_sources : Function.Surjective dst)
    (one : ∀ a, ((lineOfArcs src dst).outNbrs a).ncard = 1) :
    ∃ (e : V ≃ E) (σ : Equiv.Perm V),
      adjacencyMatrix (arcSupport src dst) =
        (adjacencyMatrix (lineOfArcs src dst)).submatrix e e ∧
      adjacencyMatrix (arcSupport src dst) = σ.permMatrix ℤ :=
  adjacency_matrices_as_permutation src dst no_sources one

example {V E : Type} [Fintype E] [DecidableEq E] (src dst : E → V)
    (unitary : IsUnitaryDigraph (lineOfArcs src dst)) (a : E) :
    {b : E | b ≠ a ∧ (lineOfArcs src dst).outNbrs b =
      (lineOfArcs src dst).outNbrs a}.ncard = ((lineOfArcs src dst).outNbrs a).ncard - 1 :=
  LineUnitary.other_equal_line_rows_count src dst unitary a

end QatlibTests.UnitarySourcePatterns
