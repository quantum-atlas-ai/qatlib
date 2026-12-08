/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnalogShadows23.AncillaReadout

@[expose] public section

namespace QatlibTests.Papers.AnalogReadout

open Qatlib.Papers.AnalogShadows23
open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout

/-- For one system qubit and two initialized ancilla qubits, every one of the
eight joint readout probabilities equals the corresponding system POVM probability. -/
theorem eight_outcome_readout (U : Matrix.unitaryGroup (Fin 2 × Fin 4) ℂ) (ρ : MState (Fin 2))
    (outcome : Fin 2 × Fin 4) :
    (((basisPOVM (Fin 2 × Fin 4)).measure (evolvedJointState U 0 ρ)) outcome : ℝ) =
      (((systemReadout U 0).measure ρ) outcome : ℝ) :=
  ancilla_readout_born U 0 ρ outcome

end QatlibTests.Papers.AnalogReadout
