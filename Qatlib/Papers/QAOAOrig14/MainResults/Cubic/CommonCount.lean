/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# The three edge types at depth one

In Sec. V of arXiv:1411.4028v1 the types with four, five and six
vertices have respectively two, one and zero common neighbors.
The count is defined on unordered pairs as in the edge sum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- Number of common neighbors of the two endpoints of an unordered pair. -/
def commonCount : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => (G.neighborFinset u ∩ G.neighborFinset v).card,
    fun _ _ => congrArg Finset.card (Finset.inter_comm _ _)⟩

/-- Evaluate the common-neighbor count on the endpoints of a given edge. -/
theorem commonCount_mk (u v : V) :
    commonCount G s(u,v) = (G.neighborFinset u ∩ G.neighborFinset v).card := rfl

variable {G} {u v : V}

/-- In a cubic graph at most two neighbors of u can also be
neighbors of its adjacent vertex v. -/
theorem commonCount_le_two (hd : G.IsRegularOfDegree 3) (h : G.Adj u v) :
    commonCount G s(u,v) ≤ 2 := by
  have hs : G.neighborFinset u ∩ G.neighborFinset v ⊆ (G.neighborFinset u).erase v := by
    intro x hx
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hv).ne.symm,hu⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h),
    card_neighborFinset_eq_degree,hd u]

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
