/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QWalkSpectra04.Th4Expander.LocalDynamics

set_option warningAsError true

open Matrix
open Qatlib.Papers.QWalkSpectra04.Th4Expander
open Qatlib.Concepts.WalkSearch.Th4Expander
open Qatlib.Concepts.WalkSearch.Detection

private def triAdj (i j : Fin 3) : Bool := decide (i ≠ j)

example (K : ℕ) :
    (correctedMarkedWalk (expanderStep 3 2 triAdj) {0} ^ K *ᵥ
      detectionInitial (expanderStep 3 2 triAdj)) ((1 : Fin 3), 1) = 0 := by
  have hsym (i j : Fin 3) : triAdj i j = triAdj j i := by
    simp [triAdj, ne_comm]
  exact expanderWalk_pow_onEdges 2 triAdj hsym {0} K (expanderInitial_onEdges 2 triAdj)
    (1, 1) (by decide)
