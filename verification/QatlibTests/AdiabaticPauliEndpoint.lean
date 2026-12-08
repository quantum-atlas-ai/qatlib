/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabaticTop06.MainResults.PauliEndpoint

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.AdiabaticPauliEndpoint

open Qatlib.Concepts.PauliClifford.PauliAlgebra (op)
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.AdiabaticTop06.MainResults

/-- The four boundary edges of a square in a five-edge register. -/
def squareBoundary : Finset (Fin 5) := {0, 1, 2, 3}

/-- One crossed boundary edge and one edge outside the square. -/
def endpointCrossing : Finset (Fin 5) := {0, 4}

/-- Two crossed boundary edges and one edge outside the square. -/
def throughCrossing : Finset (Fin 5) := {0, 1, 4}

/-- The physical endpoint anticommutator is zero, as opposed to the printed identity. -/
theorem endpoint_counterexample :
    (op (plaquetteWord squareBoundary) * op (crossingWord endpointCrossing) +
      op (crossingWord endpointCrossing) * op (plaquetteWord squareBoundary) = 0) ∧
    (op (plaquetteWord squareBoundary) * op (crossingWord endpointCrossing) +
      op (crossingWord endpointCrossing) * op (plaquetteWord squareBoundary) ≠
        (1 : Matrix (Reg 5) (Reg 5) ℂ)) := by
  have h : (squareBoundary ∩ endpointCrossing).card = 1 := by decide
  refine ⟨anticommute_of_overlap_odd _ _ ⟨0, ?_⟩, endpoint_refutes_printed_identity _ _ h⟩
  decide

/-- A string crossing two edges of the same square commutes with the plaquette. -/
theorem through_crossing_commutes :
    op (plaquetteWord squareBoundary) * op (crossingWord throughCrossing) =
      op (crossingWord throughCrossing) * op (plaquetteWord squareBoundary) := by
  apply commute_of_overlap_even
  exact ⟨1, by decide⟩

end QatlibTests.AdiabaticPauliEndpoint
