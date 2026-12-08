/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPadRun
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockUniformMachine
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingTotal

@[expose] public section

/-!
# Count the complete native execution of the padded endpoint compiler

The endpoint compiler receives the exact padded circuit from the same
finite controller. Its verified transitions and the padding transitions
all contribute to one polynomial bound.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
namespace SourceCircuit

/-- One finite native controller pads the original circuit, then emits its exact endpoint frame. -/
theorem uniform_compile {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    let pc := c.padded q hq identity
    let ext := Uniform.spare (ClockPad.outputCfg fallback (tagSymbol identity) c.padRest c.pairWord pc.input q).stk
    let steps := 1 + c.padWork q + 1 + time pc.keys pc.tags pc.stencils + 1
    Uniform.At identity steps (Uniform.initial identity c.input q) (Uniform.terminal identity ext pc.output) ∧
    (Uniform.terminal identity ext pc.output).stk Uniform.outputPort = pc.output ∧
    steps ≤ 1040063 * (((c.paddedLength q + 1) * (c.input.length + 1)) + 1) ^ 4 := by
  intro pc ext steps
  have hp := Uniform.pad_stage identity (c.pad_machine q hq identity)
  rw [Uniform.handoff identity c.padRest c.pairWord pc.input q] at hp
  have hc := c.compile_cost q hq identity
  have hframe := Uniform.frame_stage identity ext hc.1
  refine ⟨(hp.append hframe).append (Uniform.finish identity ext pc.output),
    Uniform.terminal_word identity ext pc.output, ?_⟩
  let B := (((c.paddedLength q + 1) * (c.input.length + 1)) + 1) ^ 4
  have hB : 1 ≤ B := Nat.pow_pos (Nat.succ_pos _)
  have hcost : c.padWork q + time pc.keys pc.tags pc.stencils ≤ 1040060 * B := hc.2
  change 1 + c.padWork q + 1 + time pc.keys pc.tags pc.stencils + 1 ≤ 1040063 * B
  omega

end SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
