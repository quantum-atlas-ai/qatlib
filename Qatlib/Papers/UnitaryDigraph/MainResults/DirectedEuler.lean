/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Graphs.GraphDecomp.EulerCover.DirectedTrails
public import Qatlib.Papers.UnitaryDigraph.MainResults.Eulerian.Theorem3
public import Qatlib.Papers.UnitaryDigraph.MainResults.LineRepresentation

@[expose] public section

/-!
# Euler balance and Hamiltonian line digraphs

The finite-arc Euler trail supplies the Hamiltonian cycle in [Severini2003],
Theorem 2(iii). The case of no arcs is handled separately.
The relation-based digraph version combines the result with the proved
unitary characterization to obtain Corollary 2.
-/

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Foundations.GraphDecomp.EulerCover.DirectedTrails

namespace Qatlib.Papers.UnitaryDigraph.MainResults.DirectedEuler

variable {V E : Type} (src dst : E → V)

/-- A Hamiltonian cycle of the arc line digraph induces a balanced permutation of
the original arcs, with no connectedness assumption. -/
theorem arc_balanced_of_line_hamiltonian [Finite E] (h : Hamiltonian (lineOfArcs src dst)) :
    ArcBalanced src dst := by
  obtain ⟨n, hn, c, hc, hstep⟩ := h
  let e := Equiv.ofBijective c hc
  let p := (e.symm.trans (finRotate n)).trans e
  apply (arc_balanced_iff_cycle_permutation src dst).mpr
  refine ⟨p, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective a
  have hrot : finRotate n i = next hn i := finRotate_eq_cyclicNext hn i
  have hi := hstep i
  change dst (c i) = src (c (next hn i)) at hi
  simpa [p, e, hrot] using hi

/-- With nonempty arcs and strong connectedness, Euler balance is equivalent to
a Hamiltonian cycle of the arc line digraph. The cycle visits every arc identity. -/
theorem line_hamiltonian_iff_arc_balanced [Finite E] [Nonempty E]
    (hsc : ArcStronglyConnected src dst) :
    Hamiltonian (lineOfArcs src dst) ↔ ArcBalanced src dst := by
  refine ⟨arc_balanced_of_line_hamiltonian src dst, fun hb => ?_⟩
  obtain ⟨n, hn, c, hc⟩ := exists_euler_cycle src dst hsc hb
  exact ⟨n, hn, c, c.bijective, hc⟩

/-- With no arcs, balance and the empty cycle decomposition are valid and there
is no positive-length Hamiltonian cycle of the arc line digraph. -/
theorem empty_arcs [IsEmpty E] :
    ArcBalanced src dst ∧ ¬ Hamiltonian (lineOfArcs src dst) := by
  refine ⟨(arc_balanced_iff_cycle_permutation src dst).mpr
    ⟨Equiv.refl E, fun a => isEmptyElim a⟩, ?_⟩
  rintro ⟨n, hn, c, _⟩
  exact isEmptyElim (c ⟨0, hn⟩)

/-- On the relation-based digraph, each ordered pair supplies at most one arc,
so its neighborhood degrees agree with the full arc counts. -/
theorem simple_eulerian_iff_arc_balanced [Fintype V] (D : Digraph V) [Fintype (Arc D)] :
    Eulerian D ↔ ArcBalanced (fun a : Arc D => a.val.1) (fun a => a.val.2) := by
  unfold Eulerian ArcBalanced
  exact forall_congr' fun v => by
    rw [Qatlib.Papers.UnitaryDigraph.MainResults.Eulerian.card_inArcs (D := D) v,
      Qatlib.Papers.UnitaryDigraph.MainResults.Eulerian.card_outArcs (D := D) v]

/-- Theorem 2(iii) on the relation-based digraph with at least one arc. -/
theorem simple_line_hamiltonian_iff_eulerian [Fintype V] (D : Digraph V)
    [Fintype (Arc D)] [Nonempty (Arc D)] (hsc : StronglyConnected D) :
    Hamiltonian (lineDigraph D) ↔ Eulerian D := by
  have hs : ArcStronglyConnected (fun a : Arc D => a.val.1) (fun a => a.val.2) := by
    intro u v
    have hadj : D.Adj ≤ VertexAdj (fun a : Arc D => a.val.1) (fun a => a.val.2) := by
      intro a b h
      exact ⟨⟨(a, b), h⟩, rfl, rfl⟩
    exact Relation.ReflTransGen.mono hadj u v (hsc u v)
  exact (line_hamiltonian_iff_arc_balanced _ _ hs).trans
    (simple_eulerian_iff_arc_balanced D).symm

/-- Corollary 2 on the relation-based digraph with at least one arc, using the
proved unitary-to-Eulerian implication and the actual Hamiltonian cycle. -/
theorem simple_line_hamiltonian_of_unitary [Fintype V] [DecidableEq V] (D : Digraph V)
    [Fintype (Arc D)] [DecidableEq (Arc D)] [Nonempty (Arc D)] (hsc : StronglyConnected D)
    (hU : IsUnitaryDigraph (lineDigraph D)) : Hamiltonian (lineDigraph D) :=
  (simple_line_hamiltonian_iff_eulerian D hsc).mpr
    ((Qatlib.Papers.UnitaryDigraph.MainResults.Eulerian.theorem3 D).mp hU)

end Qatlib.Papers.UnitaryDigraph.MainResults.DirectedEuler
