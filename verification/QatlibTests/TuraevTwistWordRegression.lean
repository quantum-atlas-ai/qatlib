/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TuraevViro10.MainResults.TwistWord

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.TuraevViro10.MainResults.WrtBridge
open Qatlib.Papers.TuraevViro10.MainResults

private def particles : ParticleData Bool where
  quantumDim := fun _ => 1
  quantumDim_pos := fun _ => zero_lt_one
  trivial := false
  trivial_dim := rfl

private noncomputable def twist : DehnTwist Bool 3 where
  fMove := none
  sMove := none
  sFirst := false
  cut := 0
  phase x := if x then 1 else ⟨-1, by simp [Unitary.mem_iff]⟩

/-- A diagonal twist occupies one gate in the concrete circuit and has vacuum phase minus one. -/
example :
    let v := vacuumLabel particles 3
    let c := gateCircuit (wordGates [twist])
    Run 1 c (Ket v) v = -1 ∧ QueryCount c = 0 ∧ GateCount c = 1 := by
  refine ⟨?_, rfl, rfl⟩
  rw [(heegaardAmplitude_run particles [twist]).1]
  simp [heegaardAmplitude, wordGates, DehnTwist.gates, DehnTwist.basisMoves,
    DehnTwist.phaseGate, twist, vacuumLabel, particles]
