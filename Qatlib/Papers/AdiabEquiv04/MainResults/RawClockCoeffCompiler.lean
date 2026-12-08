/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.FinCases
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStencilCompiler
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockStencilRun

@[expose] public section

/-!
# Binary wire compilation followed by exact coefficient output

The stages that compile the classical endpoint descriptions in
[AharonovEtAl2007Adiabatic], Theorem 3.1, now run on one machine. The
original finite gate labels are loaded separately in circuit order.
The source address and stencil outputs have the same term order.
-/

set_option autoImplicit false

open Turing StateTransition
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
namespace RawCoeffCompiler

/-- These stencil tapes are private because only the address input is shared. -/
inductive StencilExtra where
  | tags | reversed | records | coeffReverse | coeffOutput
  deriving DecidableEq

/-- Exactly the five nonaddress stencil tapes. -/
instance : Fintype StencilExtra where
  elems := {.tags, .reversed, .records, .coeffReverse, .coeffOutput}
  complete s := by cases s <;> simp

/-- The original binary compiler's tapes apart from its output. -/
abbrev RawExtra := NativeNorm.Stack ⊕ (Fin 4 ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Unit))

/-- The three stages share the address and stencil tapes at their boundaries. -/
abbrev Tape := RawCompiler.Stack ⊕ StencilExtra

/-- Compare tape addresses using the original compiler's finite tape equality. -/
instance : DecidableEq Tape := by
  letI : DecidableEq RawCompiler.Stack := RawCompiler.machine.kDecidableEq
  change DecidableEq (RawCompiler.Stack ⊕ StencilExtra)
  infer_instance

/-- Place the original address output at the stencil input, preserving all other tapes. -/
def stencilOrder : Tape ≃ StencilCompiler.Tape ⊕ RawExtra where
  toFun
    | .inl (.inl k) => .inr (.inl k)
    | .inl (.inr (.inl k)) => .inr (.inr (.inl k))
    | .inl (.inr (.inr (.inl k))) => .inr (.inr (.inr (.inl k)))
    | .inl (.inr (.inr (.inr k))) =>
      if k = 0 then .inr (.inr (.inr (.inr ()))) else .inl (.inl .bits)
    | .inr .tags => .inl (.inl .tags)
    | .inr .reversed => .inl (.inl .reversed)
    | .inr .records => .inl (.inl .output)
    | .inr .coeffReverse => .inl (.inr false)
    | .inr .coeffOutput => .inl (.inr true)
  invFun
    | .inl (.inl .bits) => .inl (.inr (.inr (.inr 1)))
    | .inl (.inl .tags) => .inr .tags
    | .inl (.inl .reversed) => .inr .reversed
    | .inl (.inl .output) => .inr .records
    | .inl (.inr false) => .inr .coeffReverse
    | .inl (.inr true) => .inr .coeffOutput
    | .inr (.inl k) => .inl (.inl k)
    | .inr (.inr (.inl k)) => .inl (.inr (.inl k))
    | .inr (.inr (.inr (.inl k))) => .inl (.inr (.inr (.inl k)))
    | .inr (.inr (.inr (.inr _))) => .inl (.inr (.inr (.inr 0)))
  left_inv := by
    rintro ((n | (p | (q | r))) | k)
    · rfl
    · rfl
    · rfl
    · fin_cases r <;> rfl
    · cases k <;> rfl
  right_inv := by
    rintro ((c | b) | (n | (p | (q | r))))
    · cases c <;> rfl
    · cases b <;> rfl
    · rfl
    · rfl
    · rfl
    · cases r
      rfl

/-- The shared wire tape is the output designated by the original machine. -/
theorem wire_output_tape :
    stencilOrder (.inl RawCompiler.machine.k₁) = .inl (.inl .bits) := rfl

/-- Stage control of the wire compiler, coefficient compiler, or final halt. -/
abbrev Label := RawCompiler.Label ⊕ (StencilCompiler.Label ⊕ Unit)

/-- Each compiler has its own memory component. -/
abbrev Memory (g : ℕ) := RawCompiler.Memory × StencilCompiler.Memory g

/-- The original wire compiler's reset value. -/
def rawReset : RawCompiler.Memory := RawCompiler.machine.initialState

/-- The stencil compiler's reset value. -/
def stencilReset {g : ℕ} : StencilCompiler.Memory g := (StencilCompiler.machine g).initialState

/-- Embed a raw binary symbol into the stencil machine's address alphabet. -/
def rawEncode {g : ℕ} (b : Bool) : StencilCompiler.Symbol g := .inl (.inl b)

/-- Read a raw bit in its part of the alphabet. -/
def rawDecode {g : ℕ} : StencilCompiler.Symbol g → Bool
  | .inl (.inl b) => b
  | _ => false

/-- Embed the original binary alphabet without changing any decoded bit. -/
theorem raw_inverse {g : ℕ} : Function.LeftInverse (@rawDecode g) (@rawEncode g) := fun _ => rfl

/-- Update the original wire compiler's memory. -/
def rawWrite {g : ℕ} (u : Memory g) (v : RawCompiler.Memory) : Memory g := (v, u.2)

/-- Update the stencil compiler's memory. -/
def stencilWrite {g : ℕ} (u : Memory g) (v : StencilCompiler.Memory g) : Memory g := (u.1, v)

/-- The label of an instruction in the stencil compiler. -/
def stencilLabel (l : StencilCompiler.Label) : Label := .inr (.inl l)

/-- The first control of the stencil compiler. -/
def stencilEntry : Label := stencilLabel (.inl (StencilMachine.reading true 0))

/-- The final halt control. -/
def finish : Label := .inr (.inr ())

/-- Chain the exact existing finite programs at their shared address tape. -/
def program (g : ℕ) : Label → TM2.Stmt (fun _ : Tape => StencilCompiler.Symbol g) Label (Memory g)
  | .inl l => ClockTape.statement rawEncode rawDecode Sum.inl Sum.inl stencilEntry
      (liftMemory Prod.fst rawWrite (RawCompiler.program l))
  | .inr (.inl l) => ClockTape.statement id id
      (fun k => stencilOrder.symm (.inl k)) stencilLabel finish
      (liftMemory Prod.snd stencilWrite (StencilCompiler.program g l))
  | .inr (.inr _) => TM2.Stmt.halt

/-- The fixed finite machine receives binary wire fields and the separate label tape. -/
abbrev machine (g : ℕ) : FinTM2 where
  K := Tape
  k₀ := .inl RawCompiler.machine.k₀
  k₁ := .inr .coeffOutput
  Γ _ := StencilCompiler.Symbol g
  Λ := Label
  main := .inl RawCompiler.machine.main
  σ := Memory g
  initialState := (rawReset, stencilReset)
  m := program g

/-- Put the original finite gate labels on their own tape. -/
def gateTapes {g : ℕ} (tags : List (Fin g)) : StencilExtra → List (StencilCompiler.Symbol g)
  | .tags => tags.map (fun t => .inl (StencilMachine.tag t))
  | _ => []

/-- Embed a raw wire configuration and preserve the original gate labels. -/
def rawCfg {g : ℕ} (c : RawCompiler.machine.Cfg) (tags : List (Fin g)) : (machine g).Cfg :=
  ClockTape.configuration rawEncode (Equiv.refl Tape) Sum.inl stencilEntry (gateTapes tags)
    (liftMemCfg (fun v => (v, stencilReset (g := g))) c)

/-- Embed a stencil compiler configuration after the raw compiler has finished. -/
def stencilCfg {g : ℕ} (c : (StencilCompiler.machine g).Cfg) : (machine g).Cfg :=
  ClockTape.configuration id stencilOrder stencilLabel finish (fun _ => [])
    (liftMemCfg (fun v => (rawReset, v)) c)

/-- Count native transitions of the complete compiler. -/
def At {g : ℕ} (steps : ℕ) (a b : (machine g).Cfg) : Prop :=
  (flip bind (machine g).step)^[steps] (some a) = some b

/-- Consecutive runs add their native transition counts. -/
theorem At.append {g m n : ℕ} {a b c : (machine g).Cfg} (h : At m a b) (k : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- The exact binary compiler run does not alter any of the supplied gate labels. -/
theorem raw_stage {g : ℕ} (keys : List WirePair) (tags : List (Fin g)) :
    At (RawCompiler.time keys) (rawCfg (initList RawCompiler.machine (inputCode keys)) tags)
      (rawCfg (haltList RawCompiler.machine (RawCompiler.outputBits keys)) tags) := by
  have h := lift_mem_run Prod.fst (rawWrite (g := g)) (fun v => (v, stencilReset (g := g)))
    (fun _ => rfl) (fun _ _ => rfl) RawCompiler.program _ _ _ (RawCompiler.runs keys)
  exact ClockTape.run rawEncode rawDecode raw_inverse (Equiv.refl Tape) Sum.inl stencilEntry
    (gateTapes tags) (fun l => liftMemory Prod.fst rawWrite (RawCompiler.program l))
    (program g) (fun _ => rfl) _ _ _ h

/-- The existing stencil compiler runs for the same number of steps after the wire stage. -/
theorem stencil_stage {g steps : ℕ} {a b : (StencilCompiler.machine g).Cfg}
    (h : StencilCompiler.At steps a b) : At steps (stencilCfg a) (stencilCfg b) := by
  have h' := lift_mem_run Prod.snd stencilWrite (fun v => (rawReset, v))
    (fun _ => rfl) (fun _ _ => rfl) (StencilCompiler.program g) steps a b h
  exact ClockTape.run id id (fun _ => rfl) stencilOrder stencilLabel finish (fun _ => [])
    (fun l => liftMemory Prod.snd stencilWrite (StencilCompiler.program g l)) (program g)
    (fun _ => rfl) steps _ _ h'

/-- The raw output tape and original gate labels are exactly the stencil compiler's inputs. -/
theorem joined {g : ℕ} (bits : List Bool) (tags : List (Fin g)) :
    rawCfg (haltList RawCompiler.machine bits) tags =
      stencilCfg (StencilCompiler.scanCfg (StencilMachine.cfg
        (some (StencilMachine.reading true 0)) (bits.map Sum.inl) (tags.map StencilMachine.tag) [] [])) := by
  have hRaw (k : RawCompiler.Stack) :
      (haltList RawCompiler.machine bits).stk k =
        if k = (.inr (.inr (.inr 1)) : RawCompiler.Stack) then bits else [] := by
    by_cases h : k = (.inr (.inr (.inr 1)) : RawCompiler.Stack)
    · subst k
      rfl
    · have hn : k ≠ RawCompiler.machine.k₁ := h
      simp only [haltList, dite_eq_right hn, ite_eq_right h]
  unfold rawCfg stencilCfg StencilCompiler.scanCfg ClockTape.configuration liftMemCfg
  congr 1
  funext k
  rcases k with (n | (p | (q | r))) | extra
  · simp [ClockTape.tapes, hRaw, stencilOrder]
  · simp [ClockTape.tapes, hRaw, stencilOrder]
  · simp [ClockTape.tapes, hRaw, stencilOrder]
  · fin_cases r <;> simp [ClockTape.tapes, stencilOrder, hRaw, StencilMachine.cfg,
      StencilMachine.contents, rawEncode, List.map_map, Function.comp_def]
  · cases extra <;> simp [ClockTape.tapes, stencilOrder, gateTapes, StencilMachine.cfg,
      StencilMachine.contents, List.map_map, Function.comp_def]


/-- All existing stages run on the original wire fields and label tape in one counted execution. -/
theorem runs {g n L : ℕ} (keys : List WirePair) (as : List (ClockTermCode n L)) (tags : List (Fin g))
    (rs : List (ClockLocalRecord (Fin g))) (hb : RawCompiler.outputBits keys = ClockTermCode.encode as)
    (hs : StencilMachine.resolve true as tags = some rs) :
    At (RawCompiler.time keys + ((ClockTermCode.encode as).length + rs.length + 2 +
        ((rs.length + 1) + ((ClockLocalRecord.emit rs).length + 1)) + 1))
      (rawCfg (initList RawCompiler.machine (inputCode keys)) tags)
      (stencilCfg (haltList (StencilCompiler.machine g) ((ClockLocalRecord.emit rs).map Sum.inr))) := by
  have h := raw_stage keys tags
  rw [joined, hb] at h
  exact h.append (stencil_stage (StencilCompiler.finishes as tags rs hs))

/-- The final transition halts with the coefficient output on its designated tape. -/
theorem halt_step {g : ℕ} (coeffs : List (ClockCoefficient (Fin g))) :
    At 1 (stencilCfg (haltList (StencilCompiler.machine g) (coeffs.map Sum.inr)))
      (haltList (machine g) (coeffs.map Sum.inr)) := by
  change (machine g).step (stencilCfg _) = _
  change some (TM2.Cfg.mk none (rawReset, stencilReset)
    (ClockTape.tapes id stencilOrder (haltList (StencilCompiler.machine g) (coeffs.map Sum.inr)).stk
      (fun _ => []))) = _
  congr 2
  funext k
  rcases k with (n | (p | (q | r))) | extra
  · rfl
  · rfl
  · rfl
  · fin_cases r <;> rfl
  · cases extra <;> simp [ClockTape.tapes, stencilOrder, haltList]

/-- The exact binary, stencil, coefficient and final halt transition count. -/
def sourceTime {g : ℕ} (keys : List WirePair) (rs : List (ClockLocalRecord (Fin g))) : ℕ :=
  RawCompiler.time keys + ((RawCompiler.outputBits keys).length + rs.length + 2 +
    ((rs.length + 1) + ((ClockLocalRecord.emit rs).length + 1)) + 1) + 1

/-- The same finite machine runs from the source's original wire fields
and preloaded gate labels to the ordered exact coefficient stream. -/
theorem source_runs {g n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (labels : Fin L → Fin g) :
    let keys := gateKeys L gates
    let gs := normalizedSeq (by omega : 0 < L) gates
    let addresses := ClockTermCode.clockInit :: ClockTermCode.final (sourceGateWires (L := L) gs)
    let rs := addresses.map fun a => (ClockTermCode.tagAddress hL labels a).2
    At (sourceTime keys rs)
      (rawCfg (initList RawCompiler.machine (inputCode keys)) ((List.finRange L).map labels))
      (haltList (machine g) ((ClockLocalRecord.emit rs).map Sum.inr)) := by
  intro keys gs addresses rs
  have hb : RawCompiler.outputBits keys = ClockTermCode.encode addresses := raw_address_bits hL gates
  have hs := StencilMachine.resolve_shared hL labels (sourceGateWires (L := L) gs)
  have h := (runs keys addresses ((List.finRange L).map labels) rs hb hs).append
    (halt_step (ClockLocalRecord.emit rs))
  simpa only [sourceTime, hb] using h

/-- The endpoint machine includes at least one transition per output address bit. -/
theorem address_size_le_time (keys : List WirePair) :
    (RawCompiler.outputBits keys).length ≤ RawCompiler.time keys := by
  simp only [RawCompiler.outputBits, RawCompiler.time, EndpointMachine.outputBits,
    EndpointMachine.totalSteps, List.length_cons, List.length_append]
  omega

/-- The source run has a quartic native-step bound in the binary wire input length.
The finite gate labels are already present, one for each source gate. -/
theorem source_time_le {g n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (labels : Fin L → Fin g) :
    let keys := gateKeys L gates
    let gs := normalizedSeq (by omega : 0 < L) gates
    let addresses := ClockTermCode.clockInit :: ClockTermCode.final (sourceGateWires (L := L) gs)
    let rs := addresses.map fun a => (ClockTermCode.tagAddress hL labels a).2
    sourceTime keys rs ≤ 1030000 * ((inputCode keys).length + 1) ^ 4 := by
  intro keys gs addresses rs
  have hb : RawCompiler.outputBits keys = ClockTermCode.encode addresses := raw_address_bits hL gates
  have hn : rs.length ≤ (RawCompiler.outputBits keys).length := by
    rw [hb]
    simpa only [rs, List.length_map] using ClockTermCode.address_count_le_bits addresses
  have hemit := ClockLocalRecord.emit_length_le rs
  have hbits := address_size_le_time keys
  have hraw := RawCompiler.time_le keys
  have hpos : 1 ≤ ((inputCode keys).length + 1) ^ 4 := by
    simpa using Nat.pow_le_pow_left (by omega : 1 ≤ (inputCode keys).length + 1) 4
  unfold sourceTime
  omega

end RawCoeffCompiler
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
