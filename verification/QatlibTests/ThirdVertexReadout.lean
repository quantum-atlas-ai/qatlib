/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QTriangle03.MainResults.ThirdVertexReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QTriangle03.MainResults
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.WalkSearch.WalkAlgorithms

/-! A strict consumer checks the phase word on a triangle with exactly one common neighbor. -/

private def triangle : Fin 3 → Fin 3 → Bool := fun x y => decide (x ≠ y)

private def edge : Fin 2 → Fin 3 := fun i => i.castLE (by decide)

example (ψ : QState (Fin 3)) :
    Run (triangleAdjacencyOracle triangle) (thirdVertexPhaseWord edge) (liftThirdState edge ψ) =
      liftThirdState edge (fun w => (if w = (2 : Fin 3) then -1 else 1) * ψ w) := by
  rw [(third_vertex_phase_word_run triangle edge ψ).1]
  have h : ∀ w : Fin 3, walkThird triangle edge w = decide (w = 2) := by decide
  simp only [h, decide_eq_true_eq]

#check third_vertex_readout_guarantee
