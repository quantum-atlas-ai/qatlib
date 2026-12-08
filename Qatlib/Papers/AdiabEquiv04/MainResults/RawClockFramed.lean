/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFramedRun

@[expose] public section

/-!
# Uniform classical construction of the two endpoint descriptions

[AharonovEtAl2007Adiabatic], Theorem 3.1, asserts that the local
Hamiltonian descriptions are computable in classical polynomial time.
Here the gate table is fixed and finite. Its coefficients are named
exactly, including conjugation, and the frame contains both the
addressed terms and the full ordered entry list.
-/

set_option autoImplicit false

open Turing StateTransition
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame

/-- The total count for the tag loader, wire stage, address copy,
stencil and coefficient stage, and final frame. -/
def time {g : ℕ} (keys : List WirePair) (tags : List (Fin g))
    (rs : List (ClockLocalRecord (Fin g))) : ℕ :=
  RawCompiler.time keys + 5 * (RawCompiler.outputBits keys).length + 2 * tags.length +
    2 * rs.length + (ClockLocalRecord.emit rs).length + 12

/-- The actual original stages run to completion on standard input
and output configurations with all intermediate tapes emptied. -/
theorem runs {g n L : ℕ} (keys : List WirePair) (as : List (ClockTermCode n L))
    (tags : List (Fin g)) (rs : List (ClockLocalRecord (Fin g)))
    (hb : RawCompiler.outputBits keys = ClockTermCode.encode as)
    (hs : StencilMachine.resolve true as tags = some rs) :
    At (time keys tags rs) (initList (machine g) (inputWord keys tags))
      (haltList (machine g) (outputWord (RawCompiler.outputBits keys) (ClockLocalRecord.emit rs))) := by
  have h₁ := load_stage keys tags
  have h₂ := raw_stage keys tags
  have h₃ := duplicate_stage (RawCompiler.outputBits keys) tags
  have h₄ := stencil_stage (RawCompiler.outputBits keys) (StencilCompiler.finishes as tags rs hs)
  have h₅ := frame_stage (RawCompiler.outputBits keys) (ClockLocalRecord.emit rs)
  rw [← hb] at h₄
  have h := (((h₁.append h₂).append h₃).append h₄).append h₅
  convert h using 1
  unfold time
  omega

/-- The finite-label source family shares one machine across all widths and lengths. -/
structure SourceCircuit (g : ℕ) where
  /-- Width of the original circuit. -/
  width : ℕ
  /-- Its number of ordered two-qubit gates. -/
  length : ℕ
  /-- The unary history construction uses its first and last clock stencils. -/
  two_le : 2 ≤ length
  /-- The original gate table with its computational wire addresses. -/
  gates : GateSeq width
  /-- The source's finite gate labels, in circuit order. -/
  labels : Fin length → Fin g

namespace SourceCircuit

/-- The original binary wire fields. -/
def keys {g : ℕ} (c : SourceCircuit g) : List WirePair := gateKeys c.length c.gates

/-- The original finite labels in gate order. -/
def tags {g : ℕ} (c : SourceCircuit g) : List (Fin g) := (List.finRange c.length).map c.labels

/-- The exact normalized address list for the two physical endpoints. -/
def addresses {g : ℕ} (c : SourceCircuit g) : List (ClockTermCode (normalize c.keys).1 c.length) :=
  let gs := normalizedSeq (by have := c.two_le; omega : 0 < c.length) c.gates
  .clockInit :: ClockTermCode.final (sourceGateWires gs)

/-- Each term uses its actual original gate label. -/
def stencils {g : ℕ} (c : SourceCircuit g) : List (ClockLocalRecord (Fin g)) :=
  c.addresses.map fun a => (ClockTermCode.tagAddress c.two_le c.labels a).2

/-- All source symbols appear on the designated input tape. -/
def input {g : ℕ} (c : SourceCircuit g) : List (Symbol g) := inputWord c.keys c.tags

/-- The final endpoint frame retains both the actual addresses and the exact entry list. -/
def output {g : ℕ} (c : SourceCircuit g) : List (Symbol g) :=
  outputWord (RawCompiler.outputBits c.keys) (ClockLocalRecord.emit c.stencils)

/-- The original compiled bits are the exact encoded term addresses. -/
theorem address_word {g : ℕ} (c : SourceCircuit g) :
    RawCompiler.outputBits c.keys = ClockTermCode.encode c.addresses :=
  raw_address_bits c.two_le c.gates

/-- The native loader and scanner use the original gate order and stencil types. -/
theorem ordered_labels {g : ℕ} (c : SourceCircuit g) :
    StencilMachine.resolve true c.addresses c.tags = some c.stencils :=
  StencilMachine.resolve_shared c.two_le c.labels (sourceGateWires
    (normalizedSeq (by have := c.two_le; omega : 0 < c.length) c.gates))

/-- Actual source terms use the standard output configuration of the finite machine. -/
theorem compile {g : ℕ} (c : SourceCircuit g) :
    At (time c.keys c.tags c.stencils) (initList (machine g) c.input) (haltList (machine g) c.output) :=
  runs c.keys c.addresses c.tags c.stencils c.address_word c.ordered_labels

/-- The full finite run is quartic in the source input length, including every gate label. -/
theorem compile_time_le {g : ℕ} (c : SourceCircuit g) :
    time c.keys c.tags c.stencils ≤ 1040000 * (c.input.length + 1) ^ 4 := by
  have hsize : c.input.length = c.tags.length + (inputCode c.keys).length := by
    simp [input, inputWord]
  let p := c.input.length + 1
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hp4 : p ≤ p ^ 4 := by
    have h := Nat.pow_le_pow_right hp (by decide : 1 ≤ 4)
    simpa only [pow_one] using h
  have hraw := RawCompiler.time_le c.keys
  have hraw' : RawCompiler.time c.keys ≤ 1001 * p ^ 4 :=
    hraw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [p]; omega) 4))
  have hn : c.stencils.length ≤ (RawCompiler.outputBits c.keys).length := by
    rw [c.address_word]
    simpa [stencils] using ClockTermCode.address_count_le_bits c.addresses
  have hb := RawCoeffCompiler.address_size_le_time c.keys
  have hc := ClockLocalRecord.emit_length_le c.stencils
  have ht : c.tags.length ≤ p := by dsimp [p]; omega
  have ht' : c.tags.length ≤ p ^ 4 := ht.trans hp4
  have hpos : 1 ≤ p ^ 4 := hp.trans hp4
  change time c.keys c.tags c.stencils ≤ 1040000 * p ^ 4
  unfold time
  omega

end SourceCircuit

/-- The finite-label classical construction is one standard polynomial-time TM2 computation. -/
noncomputable def compilerPoly (g : ℕ) :
    TM2ComputableInPolyTime (SourceCircuit.input (g := g)) (id : List (Symbol g) → List (Symbol g))
      SourceCircuit.output where
  tm := machine g
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 1040000 * (Polynomial.X + 1) ^ 4
  outputsFun c := {
    steps := time c.keys c.tags c.stencils
    evals_in_steps := by
      change (flip bind (machine g).step)^[time c.keys c.tags c.stencils]
        (some (initList (machine g) (c.input.map id))) =
        some (haltList (machine g) (c.output.map id))
      rw [List.map_id, List.map_id]
      exact c.compile
    steps_le_m := by simpa using c.compile_time_le
  }

/-- Read a raw address bit from the output alphabet. -/
def readAddress {g : ℕ} : Symbol g → Option Bool
  | .inl (.inl b) => some b
  | _ => none

/-- Read a coefficient from the output alphabet. -/
def readCoefficient {g : ℕ} : Symbol g → Option (ClockCoefficient (Fin g))
  | .inr c => some c
  | _ => none

/-- Both constituent words can be recovered from the single terminal frame. -/
theorem frame_roundtrip {g : ℕ} (bits : List Bool) (cs : List (ClockCoefficient (Fin g))) :
    (outputWord bits cs).filterMap readAddress = bits ∧
      (outputWord bits cs).filterMap readCoefficient = cs := by
  constructor <;> simp [outputWord, List.filterMap_map, Function.comp_def,
    RawCoeffCompiler.rawEncode, readAddress, readCoefficient]

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
