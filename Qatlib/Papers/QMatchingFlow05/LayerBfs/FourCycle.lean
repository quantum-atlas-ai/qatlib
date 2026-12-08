/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QMatchingFlow05.LayerBfs.ListMarking

/-!
# A strongly connected four-cycle with padded adjacency lists

[AmbainisSpalek2006], Sections 2–3, allows holes in rows of width at most
the vertex count. Processing the four vertices of this example costs twenty
in the proof's sum of row widths plus one. There are four actual edges.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs

/-- The unique successor of each vertex on the directed four-cycle. -/
def cycleNext (u : Fin 4) : Fin 4 := u + 1

/-- The first slot of each width-four row stores its successor. Its three
remaining legal slots are holes. -/
def fourCycleList : ListGraph 4 where
  width _ := 4
  width_le _ := le_rfl
  entry u i := if i = 0 then some (cycleNext u) else none

/-- The actual arcs represented by the four padded rows. -/
def cycleArcs : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p => ∃ i : Fin (fourCycleList.width p.1),
    fourCycleList.entry p.1 i = some p.2

/-- Every vertex reaches every other vertex through actual list entries. -/
theorem padded_cycle_strongly_connected (u v : Fin 4) :
    Relation.ReflTransGen (fun a b => (a,b) ∈ cycleArcs) u v := by
  have hops : ∀ a b : Fin 4, ∃ t : Fin 4, (cycleNext^[t.val]) a = b := by decide
  have step : ∀ a : Fin 4, (a, cycleNext a) ∈ cycleArcs := by decide
  obtain ⟨t, ht⟩ := hops u v
  rw [← ht]
  have walk (n : ℕ) :
      Relation.ReflTransGen (fun a b => (a,b) ∈ cycleArcs) u ((cycleNext^[n]) u) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail (step _)
  exact walk _

/-- With all vertices processed, the printed sum is twenty, while the edge
count plus the number of processed vertices is eight. -/
theorem cycle_refutes_edge_budget :
    cycleArcs.card = 4 ∧ (∑ v, (fourCycleList.width v + 1)) = 20 ∧
      ¬ (∑ v, (fourCycleList.width v + 1)) ≤ cycleArcs.card + Fintype.card (Fin 4) := by
  decide

end Qatlib.Papers.QMatchingFlow05.LayerBfs
