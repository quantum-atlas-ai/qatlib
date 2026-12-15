/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Queries to induced vertex subsets

In [MontanaroShao21], an OR query asks whether both endpoints of any edge
belong to the selected subset. Its answer is unit-valued and differs from
the number of edges with only one endpoint in the subset. The union of two
independent shores isolates their cross-edge relation.
-/

namespace Qatlib.Foundations.HiddenGraph.SubsetQueries

variable {V : Type*}

/-- The induced-subset OR query reports the existence of an edge inside `S`. -/
def InducedOr (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, G.Adj u v

/-- Cross-edge existence between two supplied sets. -/
def Crosses (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

/-- The cut count sees an edge once, from its inside endpoint to the outside endpoint. -/
def cutCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card

/-- Two selected vertices expose their adjacency in the induced OR model. -/
theorem induced_pair_iff [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    InducedOr G {u, v} ↔ G.Adj u v := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · exact fun h => ⟨u, by simp, v, by simp, h⟩

/-- The constrained OR answer on a union of independent sets is the bipartite cross test. -/
theorem induced_union_iff_crosses [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hA : ¬InducedOr G A) (hB : ¬InducedOr G B) :
    InducedOr G (A ∪ B) ↔ Crosses G A B := by
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact (hA ⟨u, hu, v, hv, huv⟩).elim
    · exact ⟨u, hu, v, hv, huv⟩
    · exact ⟨v, hv, u, hu, huv.symm⟩
    · exact (hB ⟨u, hu, v, hv, huv⟩).elim
  · rintro ⟨u, hu, v, hv, huv⟩
    exact ⟨u, Finset.mem_union_left _ hu, v, Finset.mem_union_right _ hv, huv⟩

end Qatlib.Foundations.HiddenGraph.SubsetQueries
