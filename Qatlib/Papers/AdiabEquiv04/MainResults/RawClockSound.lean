/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCompilerSound
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockWireMap
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockCompiler

@[expose] public section

/-!
# Physical endpoints from original binary circuit fields

The compiled references are interpreted using the source gate table.
The normalized labels preserve gate order and retain each gate matrix.
-/

set_option autoImplicit false
noncomputable section

open Turing
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- Extend the finite list of normalized gates to the model's
natural-indexed gate sequence. Only its stated prefix is used. -/
def normalizedSeq {n L : ℕ} (hL : 0 < L) (gates : GateSeq n) :
    GateSeq (normalize (gateKeys L gates)).1 :=
  fun t => normalizedGate gates (if h : t < L then ⟨t, h⟩ else ⟨0, hL⟩)

/-- Within the source prefix, the normalized sequence has the corresponding gate. -/
theorem seq_at {n L : ℕ} (hL : 0 < L) (gates : GateSeq n) (l : Fin L) :
    normalizedSeq hL gates l = normalizedGate gates l := by
  simp [normalizedSeq, l.isLt]

/-- The normalized TM2 tape is precisely the normalized gate
sequence's circuit wire input. -/
theorem circuit_input {n L : ℕ} (hL : 0 < L) (gates : GateSeq n) :
    EndpointMachine.circuitInput (sourceGateWires (L := L) (normalizedSeq hL gates)) =
      normalize (gateKeys L gates) := by
  apply Prod.ext
  · rfl
  · rw [gate_pairs]
    unfold EndpointMachine.circuitInput
    dsimp only
    have h : (fun l : Fin L =>
        ((normalizedSeq hL gates l).i.val, (normalizedSeq hL gates l).j.val)) =
        (fun l : Fin L => ((normalizedGate gates l).i.val, (normalizedGate gates l).j.val)) := by
      funext l
      rw [seq_at]
    exact congrArg List.ofFn h

/-- Running the finite compiler on original binary fields gives both
physical endpoint Hamiltonians in the normalized layout, using exact
gate coefficients from the original sequence. -/
theorem raw_source_sound {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    let keys := gateKeys L gates
    let m := (normalize keys).1
    let gs := normalizedSeq (by omega : 0 < L) gates
    let stream := RawCompiler.outputBits keys
    let last := ClockTermCode.final (sourceGateWires (L := L) gs)
    let first := ClockTermCode.clockInit :: last.drop L
    let term := ClockTermCode.sourceMatrix hL gs
    RawCompiler.At (RawCompiler.time keys)
        (initList RawCompiler.machine (inputCode keys))
        (haltList RawCompiler.machine stream) ∧
      ClockTermCode.read m L (L + m + (L - 1) + 1) stream = some (.clockInit :: last, []) ∧
      (first.map term).sum = (Hinit m L hL).mat ∧
      (last.map term).sum = (sourceFinal m L hL gs).mat ∧
      ∀ a ∈ first ++ last,
        Fintype.card (LocalClockBasis a.computationWires (a.clockWires hL)) ≤ 32 ∧
          embedClockKernel a.computationWires (a.clockWires hL)
            (localClockKernel a.computationWires (a.clockWires hL) (term a)) = term a := by
  intro keys m gs stream last first term
  refine ⟨RawCompiler.runs keys, ?_⟩
  have hStream : stream =
      EndpointMachine.outputBits (EndpointMachine.circuitInput (sourceGateWires (L := L) gs)) := by
    unfold stream RawCompiler.outputBits gs keys
    rw [circuit_input]
  rw [hStream]
  exact (source_compiler_sound hL gs).2

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
