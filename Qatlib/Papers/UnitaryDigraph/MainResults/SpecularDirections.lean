/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.UnitaryDigraph.MainResults.Defs

/-!
# Equivalent row and column definitions of a specular digraph

Definition 3 in [Severini2003] gives two equivalent neighborhood conditions.
If two distinct vertices with intersecting out-neighborhoods have equal
out-neighborhoods, the corresponding statement for incoming neighbors
follows by applying the row condition at either column of a shared row.
The equivalence needs no finiteness or nonempty-neighborhood assumptions.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs.Digraph

namespace Qatlib.Papers.UnitaryDigraph.MainResults.SpecularDirections

/-- The column condition follows from the row condition of Definition 3. -/
theorem incoming_of_outgoing {V : Type} (D : Digraph V)
    (rows : ∀ i j, i ≠ j → (D.outNbrs i ∩ D.outNbrs j).Nonempty →
      D.outNbrs i = D.outNbrs j) :
    ∀ i j, i ≠ j → (D.inNbrs i ∩ D.inNbrs j).Nonempty →
      D.inNbrs i = D.inNbrs j := by
  intro i j _ shared
  obtain ⟨u, hi, hj⟩ := shared
  have hui : D.Adj u i := mem_inNbrs.mp hi
  have huj : D.Adj u j := mem_inNbrs.mp hj
  ext v
  simp only [mem_inNbrs]
  by_cases same : v = u
  · subst v
    exact ⟨fun _ => huj, fun _ => hui⟩
  · constructor
    · intro hvi
      have equal := rows v u same ⟨i, mem_outNbrs.mpr hvi, mem_outNbrs.mpr hui⟩
      exact mem_outNbrs.mp (equal.symm ▸ mem_outNbrs.mpr huj)
    · intro hvj
      have equal := rows v u same ⟨j, mem_outNbrs.mpr hvj, mem_outNbrs.mpr huj⟩
      exact mem_outNbrs.mp (equal.symm ▸ mem_outNbrs.mpr hui)

/-- Row specularity is equivalent to the definition requiring both conditions. -/
theorem specular_iff_outgoing {V : Type} (D : Digraph V) :
    Specular D ↔ ∀ i j, i ≠ j → (D.outNbrs i ∩ D.outNbrs j).Nonempty →
      D.outNbrs i = D.outNbrs j :=
  ⟨fun h => h.1, fun h => ⟨h, incoming_of_outgoing D h⟩⟩

/-- Column specularity is equivalent to the definition requiring both conditions. -/
theorem specular_iff_incoming {V : Type} (D : Digraph V) :
    Specular D ↔ ∀ i j, i ≠ j → (D.inNbrs i ∩ D.inNbrs j).Nonempty →
      D.inNbrs i = D.inNbrs j := by
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  have rows : ∀ i j, i ≠ j → ((reverse D).outNbrs i ∩ (reverse D).outNbrs j).Nonempty →
      (reverse D).outNbrs i = (reverse D).outNbrs j := by
    simpa only [reverse_outNbrs] using h
  simpa only [reverse_inNbrs] using incoming_of_outgoing (reverse D) rows

end Qatlib.Papers.UnitaryDigraph.MainResults.SpecularDirections
