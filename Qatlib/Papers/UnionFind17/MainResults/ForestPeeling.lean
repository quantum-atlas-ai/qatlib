/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnionFind17.MainResults.LogicalCorrection
public import Qatlib.Papers.UnionFind17.MainResults.Peeling

@[expose] public section

/-!
# Correction after validation on a spanning forest

The validated support in Algorithm 1 of [UnionFind17] may contain
cycles. Any chosen spanning forest of that support has the same
cluster parities and therefore admits the measured syndrome. The
leaf-elimination output on that forest gives a supported correction.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open scoped ENat Matrix

namespace Qatlib.Papers.UnionFind17.MainResults.ErasedEdges

variable {V E K : Type*} [Fintype E] [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq E]

/-- A supplied leaf order spans all validated clusters if it uses only
validated edges and preserves their connectivity. -/
structure SpanningPeelOrder (g : ErasedEdges V E) (active : Finset E) where
  /-- The order in which forest leaves are removed. -/
  order : List (E × V)
  /-- Each designated leaf really has a unique remaining incident edge. -/
  valid : g.PeelingOrder order
  /-- Every forest edge is part of the available erased graph. -/
  included : (order.map Prod.fst).toFinset ⊆ active
  /-- Forest and available erased graph give the same partition. -/
  spans : ∀ v u, (g.activeGraph (order.map Prod.fst).toFinset).Reachable v u ↔
    (g.activeGraph active).Reachable v u

/-- Every component of a supported edge chain has even boundary parity. -/
theorem supported_boundary_cluster_even (g : ErasedEdges V E) (active : Finset E)
    (x : E → ZMod 2) (hx : ∀ e ∉ active, x e = 0) (v : V) :
    g.clusterParity active (g.boundary x) v = 0 := by
  by_contra hodd
  obtain ⟨e, hcross, he⟩ := g.exists_flipped_crossing x (g.cluster active v) hodd
  have hmem : e ∈ active := by
    by_contra hnot
    exact he (hx e hnot)
  have path := g.endpoints_reachable active e hmem
  exact hcross ⟨fun h => mem_cluster.mpr ((mem_cluster.mp h).trans path),
    fun h => mem_cluster.mpr ((mem_cluster.mp h).trans path.symm)⟩

/-- After actual half-edge growth, peeling a spanning forest returns a
correction supported on the grown physical edges with the observed syndrome. -/
theorem validated_forest_peel (g : ErasedEdges V E) (x : E → ZMod 2)
    (erasure : Finset E)
    (forest : g.SpanningPeelOrder (fullyGrown (g.validateErasure (g.boundary x) erasure))) :
    (∀ e ∉ fullyGrown (g.validateErasure (g.boundary x) erasure),
      g.peelWord forest.order (g.boundary x) e = 0) ∧
      g.boundary (g.peelWord forest.order (g.boundary x)) = g.boundary x := by
  let active := fullyGrown (g.validateErasure (g.boundary x) erasure)
  let core := (forest.order.map Prod.fst).toFinset
  obtain ⟨y, hs, hy⟩ := g.observed_validation_supports_correction x erasure
  have heven (v : V) : g.clusterParity core (g.boundary x) v = 0 := by
    have hC : g.cluster core v = g.cluster active v := by
      ext u
      exact mem_cluster.trans ((forest.spans v u).trans mem_cluster.symm)
    rw [clusterParity, hC, ← hy]
    exact g.supported_boundary_cluster_even active y hs v
  obtain ⟨z, hz, hzsyndrome⟩ := g.exists_correction_on_even_clusters core (g.boundary x) heven
  have hsolve := g.peel_word_spec forest.order forest.valid (g.boundary x)
    ⟨z, fun e he => hz e (by simpa [core] using he), hzsyndrome⟩
  refine ⟨fun e he => hsolve.1 e ?_, hsolve.2⟩
  exact fun h => he (forest.included (List.mem_toFinset.mpr h))

/-- The actual validation and leaf-elimination decoder corrects pure
erasures smaller than the CSS distance, up to the public Z stabilizer space. -/
theorem pure_erasure_forest_recovers (g : ErasedEdges V E) (c : CssData E V K)
    (hcheck : g.boundary = Matrix.mulVecLin c.hX)
    (x : E → ZMod 2) (erasure : Finset E) (herror : ∀ e ∉ erasure, x e = 0)
    (hsize : (erasure.card : ℕ∞) < cssDistance c)
    (forest : g.SpanningPeelOrder (fullyGrown (g.validateErasure (g.boundary x) erasure))) :
    x - g.peelWord forest.order (g.boundary x) ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ) := by
  obtain ⟨hs, hy⟩ := g.validated_forest_peel x erasure forest
  exact (g.pure_erasure_logical_correction c hcheck x erasure herror hsize).2 _ hs hy

end Qatlib.Papers.UnionFind17.MainResults.ErasedEdges
