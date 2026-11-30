/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TriangleFind14.SamplingCore.PairBound

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Classical
open Qatlib.Papers.TriangleFind14.MainResults
open Qatlib.Papers.TriangleFind14.SamplingCore

namespace QatlibTests.TrianglePairTests

/-- Vertex four is adjacent exactly to leaves zero and one; the other vertices are isolated. -/
def starGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u = 4 ∧ v.val < 2) ∨ (v = 4 ∧ u.val < 2))
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The distinguished two leaves are genuinely nonadjacent. -/
theorem pairNotEdge : ¬starGraph.Adj 0 1 := by
  norm_num [starGraph]

/-- The first leaf is an actual neighbor of the distinguished center. -/
theorem firstNeighbor : starGraph.Adj 0 4 := by
  norm_num [starGraph]

/-- The second leaf is an actual neighbor of the same center. -/
theorem nextNeighbor : starGraph.Adj 1 4 := by
  norm_num [starGraph]

/-- The correct all-pairs delta family contains the nonedge between the center's neighbors. -/
theorem correctMember :
    ({0, 1} : Finset (Fin 5)) ∈ correctDelta starGraph ∅ Finset.univ 4 := by
  simp only [correctDelta, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, by decide⟩, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, firstNeighbor⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, nextNeighbor⟩
  · simp [coveredByX]

/-- The legacy edge-filtered delta family omits that same pair. -/
theorem oldNotMember :
    ({0, 1} : Finset (Fin 5)) ∉ deltaSetW starGraph ∅ Finset.univ 4 := by
  intro h
  unfold deltaSetW at h
  obtain ⟨_, _, u, hu, v, hv, _, huv⟩ := mem_edgeSetIn (Finset.mem_filter.1 h).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    norm_num [starGraph] at huv

/-- The corrected family has positive size, so this regression does not use an empty delta. -/
theorem positiveDelta : 0 < (correctDelta starGraph ∅ Finset.univ 4).card := by
  exact Finset.card_pos.mpr ⟨{0, 1}, correctMember⟩

/-- A proper four-subset sample exists in the five-vertex regression. -/
theorem properSample :
    ({0, 1, 2, 3} : Finset (Fin 5)) ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4 := by
  decide

/-- The repaired old-model interface is consumed on an actual nonedge without an adjacency proof. -/
theorem useNoEdge :
    ((4 : ℝ) - 1) ^ 2 / (2 * ((Finset.univ : Finset (Fin 5)).card : ℝ) ^ 2) ≤
      subsetProb Finset.univ 4 (fun B =>
        ({0, 1} : Finset (Fin 5)) ⊆ B ∧
          ((deltaSetW starGraph ∅ B 4).card : ℝ) ≤
            8 * ((4 : ℝ) - 2) * ((4 : ℝ) - 3) /
                ((((Finset.univ : Finset (Fin 5)).card : ℝ) - 2) *
                  (((Finset.univ : Finset (Fin 5)).card : ℝ) - 3)) *
              (((deltaSetW starGraph ∅ Finset.univ 4).card : ℝ) / 3) + 16 * (4 : ℝ)) := by
  exact lemma43NoEdge starGraph ∅ Finset.univ 4 0 1 4
    (by decide) (by decide) (by decide) (Finset.mem_univ _) (Finset.mem_univ _)
    (by decide)

/-- The source-faithful all-pairs bound is consumed on the same nonedge and nonempty delta. -/
theorem useAllPairs :
    ((4 : ℝ) - 1) ^ 2 / (2 * ((Finset.univ : Finset (Fin 5)).card : ℝ) ^ 2) ≤
      subsetProb Finset.univ 4 (fun B =>
        ({0, 1} : Finset (Fin 5)) ⊆ B ∧
          ((correctDelta starGraph ∅ B 4).card : ℝ) ≤
            8 * ((4 : ℝ) - 2) * ((4 : ℝ) - 3) /
                ((((Finset.univ : Finset (Fin 5)).card : ℝ) - 2) *
                  (((Finset.univ : Finset (Fin 5)).card : ℝ) - 3)) *
              (((correctDelta starGraph ∅ Finset.univ 4).card : ℝ) / 3) + 16 * (4 : ℝ)) := by
  exact lemma43Pairs starGraph ∅ Finset.univ 4 0 1 4
    (by decide) (by decide) (by decide) (Finset.mem_univ _) (Finset.mem_univ _)
    (by decide)

/-- A real center in `X` covers the leaves and removes them from the corrected delta. -/
theorem centerCovers :
    ({0, 1} : Finset (Fin 5)) ∉ correctDelta starGraph {4} Finset.univ 4 := by
  intro h
  have hn := (Finset.mem_filter.1 h).2
  apply hn
  exact ⟨4, by simp, 0, by simp, 1, by simp, by decide,
    starGraph.adj_symm firstNeighbor, starGraph.adj_symm nextNeighbor⟩

end QatlibTests.TrianglePairTests
