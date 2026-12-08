/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeTerms
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFrameInterpretation
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockUniformCompiler

@[expose] public section

/-!
# Uniform compact descriptions of the three-local endpoints

The compiler's address frame and its retained budget tape give a compact
description of the endpoint terms in [AharonovEtAl2007Adiabatic], Theorem
3.15 and §3.2.1. A propagation record expands into the two clock-only
diagonals and the two directed transitions.
-/

set_option autoImplicit false
noncomputable section

open Turing
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame

/-- The padding controller leaves its doubled unary budget on this spectator tape. -/
def threeBudgetPort : Uniform.Tape := .inl 8

/-- Both endpoint descriptions use a single exact integer clock-penalty scale. -/
def threePenalty (q M : ℕ) : ℕ := 16 * q ^ 2 * M ^ 6

/-- With reciprocal budget q, the integer scale is the printed J at precision 1/(4q). -/
theorem three_penalty_eq (q M : ℕ) (hq : 1 ≤ q) :
    (threePenalty q M : ℝ) = (((1 / (q : ℝ)) / 4) ^ 2)⁻¹ * (M : ℝ) ^ 6 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold threePenalty
  push_cast
  field_simp [hq0]
  ring

/-- The compact word determines the ordered initial and final three-local addresses. -/
def decodeThree {g : ℕ} (n M : ℕ) (word : List (Symbol g)) :
    Option (List (ThreeClockTermCode n M) × List (ThreeClockTermCode n M)) := do
  let (codes, rest) ← ClockTermCode.read n M (M + n + (M - 1) + 1) (word.filterMap readAddress)
  if !rest.isEmpty then none else
    let final := codes.tail
    some ((ClockTermCode.clockInit :: final.drop M).flatMap ThreeClockTermCode.expand,
      final.flatMap ThreeClockTermCode.expand)

namespace SourceCircuit

/-- The verified finite controller's terminal configuration still carries the accuracy budget. -/
theorem uniform_terminal_budget {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q)
    (identity : Fin g) :
    let pc := c.padded q hq identity
    let ext := Uniform.spare (ClockPad.outputCfg fallback (tagSymbol identity) c.padRest c.pairWord pc.input q).stk
    (Uniform.terminal identity ext pc.output).stk threeBudgetPort = List.replicate (2 * q - 1) fallback := by
  intro pc ext
  simp [threeBudgetPort, Uniform.terminal, Uniform.compCfg, Uniform.compileOrder,
    Equiv.swap_apply_def, ClockTape.configuration, ClockTape.tapes, ext, Uniform.spare,
    ClockPad.outputCfg, ClockPad.flat, ClockPad.words]

/-- The address-frame reader recovers exactly the endpoint lists of the same normalized circuit. -/
theorem three_decode_output {g : ℕ} (c : SourceCircuit g) :
    let gs : GateSeq (normalize c.keys).1 := normalizedSeq (by have := c.two_le; omega : 0 < c.length) c.gates
    decodeThree (normalize c.keys).1 c.length c.output =
      some (((ClockTermCode.initial (normalize c.keys).1 c.length).flatMap ThreeClockTermCode.expand),
        (ClockTermCode.final (sourceGateWires (L := c.length) gs)).flatMap ThreeClockTermCode.expand) := by
  intro gs
  let wires : Fin c.length → Fin (normalize c.keys).1 × Fin (normalize c.keys).1 := sourceGateWires gs
  have ha : c.addresses = .clockInit :: ClockTermCode.final wires := rfl
  have hc : c.addresses.length = c.length + (normalize c.keys).1 + (c.length - 1) + 1 := by
    rw [ha, List.length_cons, ClockTermCode.final_length]
  have hread := ClockTermCode.read_encode_roundtrip c.addresses []
  have hdrop : .clockInit :: (ClockTermCode.final wires).drop c.length =
      ClockTermCode.initial (normalize c.keys).1 c.length := by
    unfold ClockTermCode.final ClockTermCode.initial
    rw [List.append_assoc, List.drop_left' (by simp)]
    rfl
  unfold decodeThree
  rw [c.output_words.1, ← hc, ← List.append_nil (ClockTermCode.encode c.addresses), hread, ha]
  change some (((ClockTermCode.clockInit :: (ClockTermCode.final wires).drop c.length).flatMap
      ThreeClockTermCode.expand), (ClockTermCode.final wires).flatMap ThreeClockTermCode.expand) = _
  rw [hdrop]

/-- The actual polynomial finite execution supplies a compact description
of both physical three-local endpoint matrices, including the penalty
scale decoded from its retained budget tape. -/
theorem uniform_compile_three {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    let pc := c.padded q hq identity
    let m := (normalize pc.keys).1
    let gs : GateSeq m := normalizedSeq (by have := pc.two_le; omega : 0 < pc.length) pc.gates
    let ext := Uniform.spare (ClockPad.outputCfg fallback (tagSymbol identity) c.padRest c.pairWord pc.input q).stk
    let stop := Uniform.terminal identity ext pc.output
    let steps := 1 + c.padWork q + 1 + time pc.keys pc.tags pc.stencils + 1
    let recovered := ((stop.stk threeBudgetPort).length + 1) / 2
    let J := (threePenalty recovered pc.length : ℝ)
    Uniform.At identity steps (Uniform.initial identity c.input q) stop ∧
      steps ≤ 1040063 * (((c.paddedLength q + 1) * (c.input.length + 1)) + 1) ^ 4 ∧
      recovered = q ∧
      ∃ first last, decodeThree m pc.length (stop.stk Uniform.outputPort) = some (first, last) ∧
        (first.map (ThreeClockTermCode.sourceMatrix pc.two_le gs J)).sum = (Hinit3 m pc.length pc.two_le J).mat ∧
        (last.map (ThreeClockTermCode.sourceMatrix pc.two_le gs J)).sum =
          (sourceFinalThree m pc.length pc.two_le gs J).mat ∧
        ∀ a ∈ first ++ last, a.computationWires.card + (a.clockWires pc.two_le).card ≤ 3 ∧
          embedClockKernel a.computationWires (a.clockWires pc.two_le)
            (localClockKernel a.computationWires (a.clockWires pc.two_le)
              (a.sourceMatrix pc.two_le gs J)) = a.sourceMatrix pc.two_le gs J := by
  intro pc m gs ext stop steps recovered J
  obtain ⟨hrun, hout, hsteps⟩ := c.uniform_compile q hq identity
  have hb := c.uniform_terminal_budget q hq identity
  have hqread : recovered = q := by
    change ((stop.stk threeBudgetPort).length + 1) / 2 = q
    change stop.stk threeBudgetPort = List.replicate (2 * q - 1) fallback at hb
    rw [hb, List.length_replicate]
    omega
  let first := (ClockTermCode.initial m pc.length).flatMap ThreeClockTermCode.expand
  let last := (ClockTermCode.final (sourceGateWires (L := pc.length) gs)).flatMap ThreeClockTermCode.expand
  refine ⟨hrun, hsteps, hqread, first, last, ?_, ?_⟩
  · show decodeThree m pc.length (stop.stk Uniform.outputPort) = _
    change stop.stk Uniform.outputPort = pc.output at hout
    rw [hout]
    exact pc.three_decode_output
  · exact ThreeClockTermCode.source_three_endpoints_local_code pc.two_le gs J

end SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
