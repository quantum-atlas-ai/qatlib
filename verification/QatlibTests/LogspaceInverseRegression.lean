/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LogspaceInv13.InverseReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MeasuredSpace.TapeLedger
open Qatlib.Papers.LogspaceInv13.InverseReadout

/-- The input counter and output stream are free. Measurement uses work cell 2 and qubit 0. -/
example :
    charge [.inputRead 10000, .hadamard 0, .measure 0 2, .outputWrite true, .outputWrite false] = 4 :=
  rfl

/-- Repeated preparations and intermediate readout keep the same work-tape footprints. -/
example :
    footprint ((List.replicate 5 [.hadamard 1, .measure 1 0]).flatten) = ⟨1, 2⟩ := by
  rw [show 5 = (4 : ℕ) + 1 from rfl, footprint_repeated]
  rfl

/-- A zero error bound specializes correctly for one output entry. -/
example (A : Matrix (Fin 1) (Fin 1) ℂ) : entrywiseError A A ≤ 0 :=
  entrywiseError_le (by decide) A A 0 (fun _ _ => by simp)

#print axioms footprint_repeated
#print axioms hermitianDilation_inverse
#print axioms successMass_ge
#print axioms streamed_inverse_bounds
