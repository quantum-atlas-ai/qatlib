/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.CutProduct

@[expose] public section

/-!
# Neighborhood, residual-graph, and cut queries from cut products

[ApersEtAl22], Lemma 4.11 and Remark 4.12, derive several queries from
the masked adjacency response. A singleton query lists the
neighborhood. Removing explicitly known edges requires subtracting
their contribution from the response. Summing all coordinates
returns the cut capacity.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.GraphQuery.CoherentCutOracle

namespace Qatlib.Papers.StarCut22.MainResults

variable {V : Type*} [DecidableEq V]

/-- The cut product for a singleton returns the whole adjacency column. -/
theorem cut_product_singleton (g : WeightedGraph V) (center v : V) :
    cutProduct g {center} v = g.weight v center := by
  by_cases hv : v = center
  · subst v
    simp [cutProduct, g.loopless]
  · simp [cutProduct, hv, adjacencyResponse]

/-- Remove the weights of explicitly known edges from a graph. -/
def knownEdgeResidual (g removed : WeightedGraph V) : WeightedGraph V where
  weight u v := g.weight u v - removed.weight u v
  symmetric u v := by rw [g.symmetric u v, removed.symmetric u v]
  loopless u := by simp [g.loopless]

/-- Subtracting the known contribution recovers exactly the oracle response
of the residual graph. -/
theorem residual_cut_product (g removed : WeightedGraph V)
    (hsub : ∀ u v, removed.weight u v ≤ g.weight u v) (s : Finset V) (v : V) :
    cutProduct (knownEdgeResidual g removed) s v = cutProduct g s v - cutProduct removed s v := by
  have h : adjacencyResponse (knownEdgeResidual g removed) s v + adjacencyResponse removed s v =
      adjacencyResponse g s v := by
    unfold adjacencyResponse
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    exact Nat.sub_add_cancel (hsub v u)
  by_cases hv : v ∈ s
  · simp [cutProduct, hv]
  · simp only [cutProduct, ite_eq_right hv]
    omega

variable [Fintype V]

/-- A query on the whole vertex set, prior to masking, returns all degrees. -/
theorem adjacency_ones_degrees (g : WeightedGraph V) :
    (fun v => adjacencyResponse g Finset.univ v) = fun v => cutValue g {v} :=
  funext (adjacency_all_eq_singleton_cut g)

/-- Summing the masked adjacency response counts every crossing edge
once, with its weight. -/
theorem cut_product_sum (g : WeightedGraph V) (s : Finset V) :
    (∑ v, cutProduct g s v) = cutValue g s := by
  rw [cutValue, cross_weight_comm]
  change (∑ v, cutProduct g s v) = ∑ v ∈ Finset.univ \ s, adjacencyResponse g s v
  rw [show Finset.univ \ s = Finset.univ.filter (fun v => v ∉ s) by ext v; simp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ s <;> simp [cutProduct, hv]

end Qatlib.Papers.StarCut22.MainResults
