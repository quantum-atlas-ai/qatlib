/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.DirectedEuler
public import Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary

@[expose] public section

/-!
# Eulerian components and unitary line digraphs

Theorem 3 and Corollary 2 of [Severini2003] connect the nonzero pattern of
a complex unitary with a cycle visiting every labelled arc of a component.
Arc labels distinguish parallel arcs and retain loops.
-/

set_option autoImplicit false
open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Foundations.GraphDecomp.EulerCover.DirectedTrails

namespace Qatlib.Papers.UnitaryDigraph.MainResults

/-- The unitary support criterion is equivalent to the existence of one
Eulerian circuit in each component with arcs. The successor permutation
traverses every labelled arc once in its own component. -/
theorem line_unitary_iff_eulerian_components {V E : Type} [Fintype E] [DecidableEq E]
    (src dst : E → V) : IsUnitaryDigraph (lineOfArcs src dst) ↔
      ∃ p : Equiv.Perm E, Follows src dst p ∧
        ∀ a b : E, p.SameCycle a b ↔ ArcWeaklyLinked src dst a b :=
  (LineUnitary.isUnitaryDigraph_lineOfArcs_iff src dst).trans
    (arc_balanced_iff_component_cycles src dst)

/-- In a strongly connected root with at least one arc, a unitary line
digraph has a Hamiltonian cycle through all its arc vertices. -/
theorem line_hamiltonian_of_unitary {V E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (src dst : E → V) (hsc : ArcStronglyConnected src dst)
    (hu : IsUnitaryDigraph (lineOfArcs src dst)) : Hamiltonian (lineOfArcs src dst) :=
  (DirectedEuler.line_hamiltonian_iff_arc_balanced src dst hsc).mpr
    ((LineUnitary.isUnitaryDigraph_lineOfArcs_iff src dst).mp hu)

end Qatlib.Papers.UnitaryDigraph.MainResults
