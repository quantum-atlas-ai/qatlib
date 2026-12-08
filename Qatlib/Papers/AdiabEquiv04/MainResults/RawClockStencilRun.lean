/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStencilRecords
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockStencil

@[expose] public section

/-!
# Native stencil decoding for the actual raw address stream

The scanner executes the finite-label part of the classical
Hamiltonian description in [AharonovEtAl2007Adiabatic], Theorem 3.1.
It takes the actual raw wire compiler output and the original label tape
as its two inputs. Each endpoint address and corresponding output stencil
occupy the same position in the shared list of terms.
-/

set_option autoImplicit false

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- On the actual binary wire compiler output, the native scanner
emits the exact stencil sequence after one step per address bit,
one step per stencil, and two empty reads. -/
theorem raw_scanner_runs {g n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (labels : Fin L → Fin g) :
    let keys := gateKeys L gates
    let gs := normalizedSeq (by omega : 0 < L) gates
    let addresses := ClockTermCode.clockInit :: ClockTermCode.final (sourceGateWires (L := L) gs)
    let stencils := addresses.map fun a => (ClockTermCode.tagAddress hL labels a).2
    let bits := RawCompiler.outputBits keys
    StencilMachine.At (bits.length + stencils.length + 2)
      (StencilMachine.cfg (some (StencilMachine.reading true 0)) (bits.map Sum.inl)
        ((List.finRange L).map fun l => StencilMachine.tag (labels l)) [] [])
      (StencilMachine.cfg none [] [] [] (stencils.map StencilMachine.record)) := by
  intro keys gs addresses stencils bits
  have hb : bits = ClockTermCode.encode addresses := raw_address_bits hL gates
  rw [hb]
  have hs := StencilMachine.resolve_shared hL labels (sourceGateWires (L := L) gs)
  simpa only [List.map_map, Function.comp_def] using
    StencilMachine.scanner_runs addresses ((List.finRange L).map labels) stencils hs

/-- Native stencil decoding is linear in the actual shared address bit length. -/
theorem raw_scanner_linear {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    let keys := gateKeys L gates
    let gs := normalizedSeq (by omega : 0 < L) gates
    let addresses := ClockTermCode.clockInit :: ClockTermCode.final (sourceGateWires (L := L) gs)
    let bits := RawCompiler.outputBits keys
    bits.length + addresses.length + 2 ≤ 2 * bits.length + 2 := by
  intro keys gs addresses bits
  rw [show bits = ClockTermCode.encode addresses from raw_address_bits hL gates]
  have h := ClockTermCode.address_count_le_bits addresses
  omega

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
