/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ElecStructure10.MainResults.IterativeReadout

/-!
# Iterative phase readout consumer

The label `5` has both bit values in its three rounds. The consumer checks
readout, rejection of a different label, and the unexpanded and expanded costs.
-/

set_option warningAsError true

open Qatlib.Papers.ElecStructure10.MainResults
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath

/-- A one-dimensional propagator with phase `-5/8`. -/
private noncomputable def propagator : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => eigenPhase (-(5 : ℝ) / 8)

/-- The unit vector for the sole basis element. -/
private def eigenstate : QState (Fin 1) := fun _ => 1

/-- The one-dimensional eigenstate is normalized. -/
private theorem eigenstate_normalized : Normalized eigenstate := by
  simp [Normalized, eigenstate]

/-- The propagator acts on the data vector by its scalar phase. -/
private theorem eigenstate_phase :
    propagator.mulVec eigenstate = eigenPhase (-(5 : ℝ) / (2 : ℝ) ^ 3) • eigenstate := by
  funext i
  norm_num [propagator, eigenstate, Matrix.mulVec, dotProduct]

example : iterativeControlPowers 3 = [4, 2, 1] := rfl

example : iterativePropagatorCalls 3 = 7 := rfl

example : iterativeCircuitMass propagator eigenstate 3 0 5 = 1 ∧
    iterativeCircuitMass propagator eigenstate 3 0 3 = 0 := by
  have h := (iterative_dyadic_readout propagator eigenstate eigenstate_normalized 3
    ⟨5, by decide⟩ eigenstate_phase).1
  constructor
  · simpa using h 5
  · simpa using h 3

#print axioms iterative_dyadic_readout
#print axioms propagator_controlled_pow
