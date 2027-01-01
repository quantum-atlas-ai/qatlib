/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Short

@[expose] public section

/-!
# Counting exceptional edges

The finite exceptional set contains at most fifteen edges per short
cycle support, with no disjointness assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

open scoped Classical

variable [Fintype V] (G)

/-- All distinct vertex supports of three-, four-, and five-cycles. -/
def supports := Finset.univ.filter (Short G)

/-- Vertices incident with a short cycle. -/
def exposed := (supports G).biUnion id

/-- A support contributes at most five vertices to the exceptional set. -/
theorem exposed_card : (exposed G).card ≤ (supports G).card * 5 := by
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_sum (s := supports G) fun S hS =>
    (Finset.mem_filter.mp hS).2.card

variable [G.LocallyFinite]

/-- Edges having at least one endpoint on a short cycle. -/
def exceptions := (exposed G).biUnion fun v => G.incidenceFinset v

/-- On a cubic graph the number of exceptions is at most fifteen
times the number of short cycle supports. -/
theorem exceptions_card (hd : G.IsRegularOfDegree 3) :
    (exceptions G).card ≤ (supports G).card * 15 := by
  refine Finset.card_biUnion_le.trans ?_
  simp only [SimpleGraph.card_incidenceFinset_eq_degree,hd.degree_eq,Finset.sum_const,
    smul_eq_mul]
  exact (Nat.mul_le_mul_right 3 (exposed_card G)).trans_eq (Nat.mul_assoc _ 5 3)

/-- Every endpoint of a nonexceptional edge is safe. -/
theorem safe_of_outside {u v : V} (h : G.Adj u v)
    (he : s(u,v) ∉ exceptions G) : Safe G u ∧ Safe G v := by
  have aux (x : V) (hx : x ∈ s(u,v)) : Safe G x := by
    intro S hS hu
    have hs : S ∈ supports G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩
    have hm : x ∈ exposed G := Finset.mem_biUnion.mpr ⟨S,hs,hu⟩
    exact he (Finset.mem_biUnion.mpr ⟨x,hm,SimpleGraph.mem_incidenceFinset.mpr
      ⟨h,hx⟩⟩)
  exact ⟨aux _ (by simp),aux _ (by simp)⟩

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
