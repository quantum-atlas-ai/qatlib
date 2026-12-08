/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.UnitaryDigraph.MainResults.EulerianPatterns
import Qatlib.Papers.UnitaryDigraph.MainResults.ParallelValencies
import Qatlib.Papers.UnitaryDigraph.MainResults.PermutedPatterns
import Qatlib.Papers.UnitaryDigraph.MainResults.DisconnectedPatternUnitary
import Qatlib.Papers.UnitaryDigraph.MainResults.WalkReadout
import Qatlib.Papers.UnitaryDigraph.MainResults.LineRepresentation
import Qatlib.Papers.UnitaryDigraph.MainResults.Defs
import Qatlib.Foundations.PureStateMath.Qubit

/-! # Consumers of line-graph Eulerian criteria and corrected support claims -/

set_option autoImplicit false

open Qatlib.Papers.UnitaryDigraph.MainResults.Defs
open Qatlib.Papers.UnitaryDigraph.MainResults
open Qatlib.Papers.UnitaryDigraph.MainResults.ParallelValencies
open Qatlib.Foundations.GraphDecomp.EulerCover.DirectedTrails
open Qatlib.Foundations.PureStateMath

namespace QatlibTests.UnitaryDigraphPatterns

example {V E : Type} (src dst : E → V) (x y : E) :
    (lineOfArcs src dst).Adj x y ↔ dst x = src y := Iff.rfl

example : IsUnitaryDigraph (nCycle 4) := SmallPatterns.four_cycle_unitary

example : ¬Hamiltonian (lineOfArcs twoVertexSrc twoVertexDst) := by
  intro h
  have h0 := DirectedEuler.arc_balanced_of_line_hamiltonian twoVertexSrc twoVertexDst h 0
  rw [two_vertex_in_out_arc_counts.1, two_vertex_in_out_arc_counts.2] at h0
  exact (by decide : (1 : ℕ) ≠ 2) h0

example : IsUnitaryDigraph (lineOfArcs threeVertexSrc threeVertexDst) :=
  (LineUnitary.isUnitaryDigraph_lineOfArcs_iff _ _).mpr three_vertex_arc_balance

example : ¬IsUnitaryDigraph (DisconnectedPattern.graph true) :=
  DisconnectedPattern.no_unitary true

example {V E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (src dst : E → V)
    (hconn : ArcStronglyConnected src dst) (hu : IsUnitaryDigraph (lineOfArcs src dst)) :
    Hamiltonian (lineOfArcs src dst) := line_hamiltonian_of_unitary src dst hconn hu

example {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (s : E → V) (ψ : QState E)
    (hψ : Normalized ψ) : ∑ v, WalkReadout.vertexMass s ψ v = 1 :=
  (WalkReadout.endpoint_mass_law s ψ hψ).2

end QatlibTests.UnitaryDigraphPatterns
