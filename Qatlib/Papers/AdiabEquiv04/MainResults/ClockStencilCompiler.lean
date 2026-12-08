/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCoeffMachine
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStencilRun
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockTapeEmbedding
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockMemStages

@[expose] public section

/-!
# A single machine scans addresses and emits exact coefficients

For the finite coefficient encoding of [AharonovEtAl2007Adiabatic],
Theorem 3.1, the scanner and coefficient emitter share one tape.
The stencil symbols written by the first stage already have the
alphabet expected by the second stage.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults
namespace StencilCompiler

/-- The scanner's alphabet together with the emitted coefficients. -/
abbrev Symbol (g : ℕ) := StencilMachine.Symbol g ⊕ ClockCoefficient (Fin g)

/-- The emitter reads its already encoded stencil from the shared tape. -/
def emitEncode {g : ℕ} : CoeffMachine.Symbol g → Symbol g
  | .inl r => .inl (StencilMachine.record r)
  | .inr c => .inr c

/-- Interpret emitter symbols, with a default on unused raw bit or tag symbols. -/
def emitDecode {g : ℕ} : Symbol g → CoeffMachine.Symbol g
  | .inl (.inr (.inr r)) => .inl r
  | .inr c => .inr c
  | _ => .inr .zero

/-- The emitter's private alphabet embeds without loss. -/
theorem emit_inverse {g : ℕ} : Function.LeftInverse (@emitDecode g) (@emitEncode g) := by
  intro s
  cases s <;> rfl

/-- Read scanner symbols, with a default on the unused coefficient part. -/
def scanDecode {g : ℕ} : Symbol g → StencilMachine.Symbol g
  | .inl s => s
  | .inr _ => .inl false

/-- The scanner's private alphabet embeds without loss. -/
theorem scan_inverse {g : ℕ} : Function.LeftInverse (@scanDecode g) Sum.inl := fun _ => rfl

/-- The scanner's tapes, plus two private coefficient tapes. -/
abbrev Tape := StencilMachine.Tape ⊕ Bool

/-- Scanner tapes other than its result tape. -/
inductive Spare where
  | bits | tags | reversed

/-- The scanner's output tape is the emitter's input tape. -/
def emitOrder : Tape ≃ CoeffMachine.Tape ⊕ Spare where
  toFun
    | .inl .bits => .inr .bits
    | .inl .tags => .inr .tags
    | .inl .reversed => .inr .reversed
    | .inl .output => .inl .input
    | .inr false => .inl .reversed
    | .inr true => .inl .output
  invFun
    | .inr .bits => .inl .bits
    | .inr .tags => .inl .tags
    | .inr .reversed => .inl .reversed
    | .inl .input => .inl .output
    | .inl .reversed => .inr false
    | .inl .output => .inr true
  left_inv := by rintro (s | b) <;> cases ‹_› <;> rfl
  right_inv := by rintro (e | s) <;> cases ‹_› <;> rfl

/-- The combined program runs the scanner, the emitter, and the final halt. -/
abbrev Label := StencilMachine.Label ⊕ (Bool ⊕ Unit)

/-- Each stage sees only its own memory component. -/
abbrev Memory (g : ℕ) := StencilMachine.Memory g × Option (CoeffMachine.Symbol g)

/-- Update the scanner component of memory. -/
def scanWrite {g : ℕ} (u : Memory g) (v : StencilMachine.Memory g) : Memory g := (v, u.2)

/-- Update the emitter component of memory. -/
def emitWrite {g : ℕ} (u : Memory g) (v : Option (CoeffMachine.Symbol g)) : Memory g := (u.1, v)

/-- The label of the coefficient pass. -/
def emitLabel (b : Bool) : Label := .inr (.inl b)

/-- The first coefficient pass label. -/
def emitEntry : Label := emitLabel false

/-- The final control label of the combined program. -/
def finish : Label := .inr (.inr ())

/-- Program each stage on its own alphabet, tapes, and memory.
A completed scan enters the emitter with the same tape bytes. -/
def program (g : ℕ) : Label → TM2.Stmt (fun _ : Tape => Symbol g) Label (Memory g)
  | .inl l => ClockTape.statement Sum.inl scanDecode Sum.inl Sum.inl emitEntry
      (liftMemory Prod.fst scanWrite (StencilMachine.program g l))
  | .inr (.inl l) => ClockTape.statement emitEncode emitDecode
      (fun k => emitOrder.symm (.inl k)) emitLabel finish
      (liftMemory Prod.snd emitWrite (CoeffMachine.program g l))
  | .inr (.inr _) => TM2.Stmt.halt

/-- The scanner and emitter execute as one finite native machine. -/
abbrev machine (g : ℕ) : FinTM2 where
  K := Tape
  k₀ := .inl .bits
  k₁ := .inr true
  Γ _ := Symbol g
  Λ := Label
  main := .inl (StencilMachine.reading true 0)
  σ := Memory g
  initialState := ((none, none), none)
  m := program g

/-- Embed a scanner configuration in the combined machine. -/
def scanCfg {g : ℕ} (c : (StencilMachine.machine g).Cfg) : (machine g).Cfg :=
  ClockTape.configuration Sum.inl (Equiv.refl Tape) Sum.inl emitEntry (fun _ => [])
    (liftMemCfg (fun v => (v, none)) c)

/-- Embed an emitter configuration in the combined machine. -/
def emitCfg {g : ℕ} (c : (CoeffMachine.machine g).Cfg) : (machine g).Cfg :=
  ClockTape.configuration emitEncode emitOrder emitLabel finish (fun _ => [])
    (liftMemCfg (fun v => ((none, none), v)) c)

/-- Exact counted execution of the combined machine. -/
def At {g : ℕ} (steps : ℕ) (a b : (machine g).Cfg) : Prop :=
  (flip bind (machine g).step)^[steps] (some a) = some b

/-- Consecutive executions add their lengths. -/
theorem At.append {g m n : ℕ} {a b c : (machine g).Cfg} (h : At m a b) (k : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- The scanner executes its original instructions inside the combined machine. -/
theorem scan_stage {g steps : ℕ} {a b : (StencilMachine.machine g).Cfg}
    (h : StencilMachine.At steps a b) : At steps (scanCfg a) (scanCfg b) := by
  have h' := lift_mem_run Prod.fst scanWrite (fun v => (v, none))
    (fun _ => rfl) (fun _ _ => rfl) (StencilMachine.program g) steps a b h
  exact ClockTape.run Sum.inl scanDecode scan_inverse (Equiv.refl Tape) Sum.inl emitEntry
    (fun _ => []) (fun l => liftMemory Prod.fst scanWrite (StencilMachine.program g l))
    (program g) (fun _ => rfl) steps _ _ h'

/-- The emitter executes its original instructions on the shared stencil tape. -/
theorem emit_stage {g steps : ℕ} {a b : (CoeffMachine.machine g).Cfg}
    (h : CoeffMachine.At steps a b) : At steps (emitCfg a) (emitCfg b) := by
  have h' := lift_mem_run Prod.snd emitWrite (fun v => ((none, none), v))
    (fun _ => rfl) (fun _ _ => rfl) (CoeffMachine.program g) steps a b h
  exact ClockTape.run emitEncode emitDecode emit_inverse emitOrder emitLabel finish
    (fun _ => []) (fun l => liftMemory Prod.snd emitWrite (CoeffMachine.program g l))
    (program g) (fun _ => rfl) steps _ _ h'

/-- The scanner's terminating state is the emitter's initial state with identical tape contents. -/
theorem joined {g : ℕ} (rs : List (ClockLocalRecord (Fin g))) :
    scanCfg (StencilMachine.cfg none [] [] [] (rs.map StencilMachine.record)) =
      emitCfg (initList (CoeffMachine.machine g) (CoeffMachine.inWord rs)) := by
  rw [show initList (CoeffMachine.machine g) (CoeffMachine.inWord rs) =
      CoeffMachine.cfg (some false) (CoeffMachine.inWord rs) [] [] from by
        unfold initList CoeffMachine.cfg
        congr 1
        funext k
        cases k <;> rfl]
  unfold scanCfg emitCfg ClockTape.configuration liftMemCfg
  congr 1
  funext k
  rcases k with k | k
  · cases k
    · rfl
    · rfl
    · rfl
    · simp [ClockTape.tapes, StencilMachine.cfg, StencilMachine.contents, emitOrder, CoeffMachine.cfg,
        CoeffMachine.contents, CoeffMachine.inWord, List.map_map, Function.comp_def, emitEncode]
  · cases k <;> rfl

/-- From a compiled address stream and its supplied gate labels, this
single machine returns exactly the coefficient list in the source term order. -/
theorem runs {g n L : ℕ} (as : List (ClockTermCode n L)) (tags : List (Fin g))
    (rs : List (ClockLocalRecord (Fin g))) (h : StencilMachine.resolve true as tags = some rs) :
    At ((ClockTermCode.encode as).length + rs.length + 2 +
        ((rs.length + 1) + ((ClockLocalRecord.emit rs).length + 1)))
      (scanCfg (StencilMachine.cfg (some (StencilMachine.reading true 0))
        ((ClockTermCode.encode as).map Sum.inl) (tags.map StencilMachine.tag) [] []))
      (emitCfg (haltList (CoeffMachine.machine g) (CoeffMachine.outWord (ClockLocalRecord.emit rs)))) := by
  have h₁ := scan_stage (StencilMachine.scanner_runs as tags rs h)
  rw [joined] at h₁
  exact h₁.append (emit_stage (CoeffMachine.runs rs))

/-- The combined run includes a final native transition to the halted state. -/
theorem finishes {g n L : ℕ} (as : List (ClockTermCode n L)) (tags : List (Fin g))
    (rs : List (ClockLocalRecord (Fin g))) (h : StencilMachine.resolve true as tags = some rs) :
    At ((ClockTermCode.encode as).length + rs.length + 2 +
        ((rs.length + 1) + ((ClockLocalRecord.emit rs).length + 1)) + 1)
      (scanCfg (StencilMachine.cfg (some (StencilMachine.reading true 0))
        ((ClockTermCode.encode as).map Sum.inl) (tags.map StencilMachine.tag) [] []))
      (haltList (machine g) ((ClockLocalRecord.emit rs).map Sum.inr)) := by
  have h₁ := runs as tags rs h
  have h₂ : At 1 (emitCfg (haltList (CoeffMachine.machine g)
      (CoeffMachine.outWord (ClockLocalRecord.emit rs))))
      (haltList (machine g) ((ClockLocalRecord.emit rs).map Sum.inr)) := by
    change (machine g).step (emitCfg _) = _
    change some (TM2.Cfg.mk none ((none, none), none)
      (ClockTape.tapes emitEncode emitOrder
        (haltList (CoeffMachine.machine g) (CoeffMachine.outWord (ClockLocalRecord.emit rs))).stk
        (fun _ => []))) = _
    congr 2
    funext k
    rcases k with k | k
    · cases k <;> rfl
    · cases k
      · rfl
      · change ((ClockLocalRecord.emit rs).map Sum.inr).map emitEncode =
          (ClockLocalRecord.emit rs).map Sum.inr
        simp [List.map_map, Function.comp_def, emitEncode]
  exact h₁.append h₂

end StencilCompiler
end Qatlib.Papers.AdiabEquiv04.MainResults
