/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockEndpointPolytime
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockEndpointDescription

@[expose] public section

/-!
# Soundness of the uniform compiler for the physical endpoint operators

The machine output uses the circuit's table of gate entries. Interpreting
the two decoded lists with this unchanged table yields the exact
Hamiltonians of the five-local construction in Theorem 3.1.
-/

set_option autoImplicit false
noncomputable section

open Turing
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The compiler output decodes to the physical initial and final
Hamiltonians, with at most five wires per term. -/
theorem source_compiler_sound {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    let wires := sourceGateWires (L := L) gates
    let desc := EndpointMachine.circuitInput wires
    let stream := EndpointMachine.outputBits desc
    let last := ClockTermCode.final wires
    let first := ClockTermCode.clockInit :: last.drop L
    let term := ClockTermCode.sourceMatrix hL gates
    EndpointMachine.At (EndpointMachine.totalSteps desc)
        (initList EndpointMachine.machine (EndpointMachine.inputBits desc))
        (haltList EndpointMachine.machine stream) ∧
      ClockTermCode.read n L (L + n + (L - 1) + 1) stream = some (.clockInit :: last, []) ∧
      (first.map term).sum = (Hinit n L hL).mat ∧
      (last.map term).sum = (sourceFinal n L hL gates).mat ∧
      ∀ a ∈ first ++ last,
        Fintype.card (LocalClockBasis a.computationWires (a.clockWires hL)) ≤ 32 ∧
          embedClockKernel a.computationWires (a.clockWires hL)
            (localClockKernel a.computationWires (a.clockWires hL) (term a)) = term a := by
  intro wires desc stream last first term
  refine ⟨EndpointMachine.runs desc, EndpointMachine.output_decodes wires, ?_⟩
  have hfirst : first = ClockTermCode.initial n L := (EndpointMachine.initial_suffix wires).symm
  obtain ⟨_, _, _, _, hI, hF, hLocal⟩ := source_encoded_endpoints hL gates
  rw [hfirst]
  exact ⟨hI, hF, hLocal⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
