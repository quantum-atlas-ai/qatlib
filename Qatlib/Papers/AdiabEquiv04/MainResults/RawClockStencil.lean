/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStencilDecode
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockSound

@[expose] public section

/-!
# Resolve the stencils of the original binary wire compiler

The actual address stream used in the classical reduction of
[AharonovEtAl2007Adiabatic], Theorem 3.1, determines each local stencil
when supplied with the original gate labels. Wire renumbering preserves
the gate order.
-/

set_option autoImplicit false

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- Recover every shared endpoint stencil from the real wire compiler with
the original gate labels, retaining the exact physical wire addresses. -/
theorem raw_stencil_decode {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (labels : Fin L → Gate) :
    let keys := gateKeys L gates
    let m := (normalize keys).1
    let gs := normalizedSeq (by omega : 0 < L) gates
    let addresses := ClockTermCode.clockInit :: ClockTermCode.final (sourceGateWires (L := L) gs)
    ClockTermCode.decodeStencils hL labels (n := m) (L + m + (L - 1) + 1)
        (RawCompiler.outputBits keys) =
      some (addresses.map (ClockTermCode.tagAddress hL labels), []) := by
  intro keys m gs addresses
  unfold ClockTermCode.decodeStencils
  rw [(raw_source_sound hL gates).2.1]
  rfl

/-- The actual raw compiler output is the exact shared address stream. -/
theorem raw_address_bits {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    let keys := gateKeys L gates
    let gs := normalizedSeq (by omega : 0 < L) gates
    let addresses := ClockTermCode.clockInit :: ClockTermCode.final (sourceGateWires (L := L) gs)
    RawCompiler.outputBits keys = ClockTermCode.encode addresses := by
  intro keys gs addresses
  exact (congrArg EndpointMachine.outputBits (circuit_input (by omega : 0 < L) gates)).symm.trans
    (EndpointMachine.output_matches _)

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
