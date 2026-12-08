/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFinitePorts
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPrefixTransfer
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockTapeCopy
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockCoeffCompiler

@[expose] public section

/-!
# Finite control for the complete endpoint matrix description

A typed label prefix and the binary wire fields use one input tape.
The final output tape holds the addressed terms followed by their
exact coefficient symbols. The two alphabet parts keep the frame
unambiguous, without making assumptions on the encoded wire values.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame

/-- The raw bits, labels, stencils, and coefficients share one finite alphabet. -/
abbrev Symbol (g : ℕ) := StencilCompiler.Symbol g

/-- One reusable transfer scratch tape and one retained-address tape. -/
abbrev Tape := RawCoeffCompiler.Tape ⊕ Bool

/-- The larger tape type retains the underlying compiler's decidable equality. -/
instance : DecidableEq Tape := by
  letI : DecidableEq RawCoeffCompiler.Tape := (RawCoeffCompiler.machine 0).kDecidableEq
  change DecidableEq (RawCoeffCompiler.Tape ⊕ Bool)
  infer_instance

/-- The source encoding begins on the original raw wire input tape. -/
def inputTape : Tape := .inl (.inl RawCompiler.machine.k₀)

/-- The prefix loader deposits labels on the original scanner label tape. -/
def labelTape : Tape := .inl (.inr .tags)

/-- The scanner reads the tape written by the original raw wire compiler. -/
def addressTape : Tape := .inl (.inl RawCompiler.machine.k₁)

/-- The original coefficient output tape also receives the final addressed frame. -/
def outputTape : Tape := .inl (.inr .coeffOutput)

/-- The address copy is kept on the added saved-address tape. -/
def savedTape : Tape := .inr true

/-- The auxiliary transitions reuse their one reverse stack. -/
def scratchTape : Tape := .inr false

/-- The original binary stage writes into its unchanged cache of native tapes. -/
def rawOrder : Tape ≃ RawCompiler.Stack ⊕ (RawCoeffCompiler.StencilExtra ⊕ Bool) :=
  Equiv.sumAssoc _ _ _

/-- The address copy is outside the original stencil stage's tape layout. -/
def stencilOrder : Tape ≃ StencilCompiler.Tape ⊕ (RawCoeffCompiler.RawExtra ⊕ Bool) :=
  (Equiv.sumCongr RawCoeffCompiler.stencilOrder (Equiv.refl Bool)).trans (Equiv.sumAssoc _ _ _)

/-- Three small tape operations connect the original wire and stencil stages. -/
inductive Transfer where
  | load | copy | frame
  deriving DecidableEq

/-- The transfer controls are finite. -/
instance : Fintype Transfer where
  elems := {.load, .copy, .frame}
  complete p := by cases p <;> simp

/-- Place each three-tape operation at its physical source, scratch, and destination. -/
def transferTapes (p : Transfer) (i : Fin 3) : Tape :=
  let ends := match p with
    | .load => (inputTape, labelTape)
    | .copy => (addressTape, savedTape)
    | .frame => (savedTape, outputTape)
  if i = 0 then ends.1 else if i = 1 then scratchTape else ends.2

/-- The source, scratch, and destination are different for all three transfers. -/
theorem transfer_injective (p : Transfer) : Function.Injective (transferTapes p) := by
  intro i j
  cases p <;> fin_cases i <;> fin_cases j <;> decide

/-- Labels occupy one alphabet part distinct from all raw bit and coefficient symbols. -/
def tagSymbol {g : ℕ} (t : Fin g) : Symbol g := .inl (StencilMachine.tag t)

/-- Read label-prefix markers without inspecting the wire address contents. -/
def isTag {g : ℕ} : Symbol g → Bool
  | .inl (.inr (.inl _)) => true
  | _ => false

/-- Encode the source's tags and wire fields on a single tape. -/
def inputWord {g : ℕ} (keys : List WirePair) (tags : List (Fin g)) : List (Symbol g) :=
  tags.map tagSymbol ++ (inputCode keys).map RawCoeffCompiler.rawEncode

/-- Encode a pair of address and coefficient streams on one terminal tape. -/
def outputWord {g : ℕ} (addresses : List Bool) (coeffs : List (ClockCoefficient (Fin g))) :
    List (Symbol g) :=
  addresses.map RawCoeffCompiler.rawEncode ++ coeffs.map Sum.inr

/-- Each phase has its original control label plus a final halt. -/
abbrev Label := RawCompiler.Label ⊕ (StencilCompiler.Label ⊕ ((Transfer × Bool) ⊕ Unit))

/-- The raw and stencil memories are reused, with one auxiliary symbol register. -/
abbrev Memory (g : ℕ) := RawCoeffCompiler.Memory g × Option (Symbol g)

/-- All phase-local memories begin in their original reset states. -/
def reset {g : ℕ} : Memory g := ((RawCoeffCompiler.rawReset, RawCoeffCompiler.stencilReset), none)

/-- Read the raw binary phase memory. -/
def rawRead {g : ℕ} (m : Memory g) : RawCompiler.Memory := m.1.1

/-- Update only the raw binary phase memory. -/
def rawWrite {g : ℕ} (m : Memory g) (v : RawCompiler.Memory) : Memory g := ((v, m.1.2), m.2)

/-- Read the stencil phase memory. -/
def stencilRead {g : ℕ} (m : Memory g) : StencilCompiler.Memory g := m.1.2

/-- Update only the stencil phase memory. -/
def stencilWrite {g : ℕ} (m : Memory g) (v : StencilCompiler.Memory g) : Memory g := ((m.1.1, v), m.2)

/-- Update only the transfer's working symbol. -/
def transferWrite {g : ℕ} (m : Memory g) (v : Option (Symbol g)) : Memory g := (m.1, v)

/-- Enter the stencil program with temporary state cleared. -/
def stencilLabel (l : StencilCompiler.Label) : Label := .inr (.inl l)

/-- The native label of the selected transfer mode. -/
def transferLabel (p : Transfer) (b : Bool) : Label := .inr (.inr (.inl (p, b)))

/-- Each auxiliary halt continues at the next phase. -/
def transferDone : Transfer → Label
  | .load => .inl RawCompiler.machine.main
  | .copy => stencilLabel (.inl (StencilMachine.reading true 0))
  | .frame => .inr (.inr (.inr ()))

/-- The default symbol on an empty read, which is never emitted. -/
def fallback {g : ℕ} : Symbol g := RawCoeffCompiler.rawEncode false

/-- The small native operations share the transfer scratch tape. -/
def transferProgram (g : ℕ) : Transfer → Bool → TM2.Stmt (fun _ : Fin 3 => Symbol g) Bool
    (Option (Symbol g))
  | .load => ClockPrefix.program fallback isTag
  | .copy => ClockCopy.program fallback
  | .frame => ClockPrefix.program fallback (fun _ => true)

/-- Execute the source loader, raw wire compiler, address copy, stencil compiler, and final frame. -/
def program (g : ℕ) : Label → TM2.Stmt (fun _ : Tape => Symbol g) Label (Memory g)
  | .inl l => ClockTape.statement RawCoeffCompiler.rawEncode RawCoeffCompiler.rawDecode
      (fun k => rawOrder.symm (.inl k)) Sum.inl (transferLabel .copy false)
      (liftMemory rawRead rawWrite (RawCompiler.program l))
  | .inr (.inl l) => ClockTape.statement id id (fun k => stencilOrder.symm (.inl k))
      stencilLabel (transferLabel .frame false)
      (liftMemory stencilRead stencilWrite (StencilCompiler.program g l))
  | .inr (.inr (.inl (p, b))) => ClockTape.statement id id
      (fun k => (ClockTape.threeOrder (transferTapes p) (transfer_injective p)).symm (.inl k))
      (transferLabel p) (transferDone p)
      (liftMemory Prod.snd transferWrite (transferProgram g p b))
  | .inr (.inr (.inr _)) => TM2.Stmt.halt

/-- The complete framed compiler has standard input and output tapes. -/
abbrev machine (g : ℕ) : FinTM2 where
  K := Tape
  k₀ := inputTape
  k₁ := outputTape
  Γ _ := Symbol g
  Λ := Label
  main := transferLabel .load false
  σ := Memory g
  initialState := reset
  m := program g

/-- During the wire stage, only the loaded gate labels occupy a spectator tape. -/
def rawSpectators {g : ℕ} (t : List (Fin g)) :
    RawCoeffCompiler.StencilExtra ⊕ Bool → List (Symbol g)
  | .inl .tags => t.map tagSymbol
  | _ => []

/-- During stencil construction, the copied bits remain on their own spectator tape. -/
def stencilSpectators {g : ℕ} (address : List Bool) :
    RawCoeffCompiler.RawExtra ⊕ Bool → List (Symbol g)
  | .inr true => address.map RawCoeffCompiler.rawEncode
  | _ => []

/-- Regard a running wire compiler as the wire phase of the framed machine. -/
def rawCfg {g : ℕ} (c : RawCompiler.machine.Cfg) (tags : List (Fin g)) : (machine g).Cfg :=
  ClockTape.configuration RawCoeffCompiler.rawEncode rawOrder Sum.inl (transferLabel .copy false)
    (rawSpectators tags)
    (liftMemCfg (fun v => ((v, RawCoeffCompiler.stencilReset (g := g)), none)) c)

/-- Regard a running stencil compiler as the stencil phase, retaining the original addresses. -/
def stencilCfg {g : ℕ} (c : (StencilCompiler.machine g).Cfg) (address : List Bool) :
    (machine g).Cfg :=
  ClockTape.configuration id stencilOrder stencilLabel (transferLabel .frame false)
    (stencilSpectators address) (liftMemCfg (fun v => ((RawCoeffCompiler.rawReset, v), none)) c)

/-- Regard a three-tape auxiliary execution as one phase of the framed program. -/
def transferCfg {g : ℕ} (p : Transfer) (externalTapes : Tape → List (Symbol g))
    (c : TM2.Cfg (fun _ : Fin 3 => Symbol g) Bool (Option (Symbol g))) : (machine g).Cfg :=
  ClockTape.configuration id (ClockTape.threeOrder (transferTapes p) (transfer_injective p))
    (transferLabel p) (transferDone p) (fun k => externalTapes k.val)
    (liftMemCfg (fun v => (reset.1, v)) c)

/-- Count exact native transitions of the complete framed machine. -/
def At {g : ℕ} (steps : ℕ) (a b : (machine g).Cfg) : Prop :=
  (flip bind (machine g).step)^[steps] (some a) = some b

/-- Consecutive executions add their exact native step counts. -/
theorem At.append {g m n : ℕ} {a b c : (machine g).Cfg} (h : At m a b) (k : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- Every existing binary wire instruction executes unchanged in the framed machine. -/
theorem raw_stage {g : ℕ} (keys : List WirePair) (tags : List (Fin g)) :
    At (RawCompiler.time keys) (rawCfg (initList RawCompiler.machine (inputCode keys)) tags)
      (rawCfg (haltList RawCompiler.machine (RawCompiler.outputBits keys)) tags) := by
  have h := lift_mem_run rawRead (rawWrite (g := g))
    (fun v => ((v, RawCoeffCompiler.stencilReset (g := g)), none))
    (fun _ => rfl) (fun _ _ => rfl) RawCompiler.program _ _ _ (RawCompiler.runs keys)
  exact ClockTape.run RawCoeffCompiler.rawEncode RawCoeffCompiler.rawDecode RawCoeffCompiler.raw_inverse
    rawOrder Sum.inl (transferLabel .copy false) (rawSpectators tags)
    (fun l => liftMemory rawRead rawWrite (RawCompiler.program l)) (program g)
    (fun _ => rfl) _ _ _ h

/-- The complete stencil execution preserves the exact saved address bits. -/
theorem stencil_stage {g steps : ℕ} {a b : (StencilCompiler.machine g).Cfg} (address : List Bool)
    (h : StencilCompiler.At steps a b) : At steps (stencilCfg a address) (stencilCfg b address) := by
  have h' := lift_mem_run stencilRead stencilWrite (fun v => ((RawCoeffCompiler.rawReset, v), none))
    (fun _ => rfl) (fun _ _ => rfl) (StencilCompiler.program g) steps a b h
  exact ClockTape.run id id (fun _ => rfl) stencilOrder stencilLabel (transferLabel .frame false)
    (stencilSpectators address) (fun l => liftMemory stencilRead stencilWrite (StencilCompiler.program g l))
    (program g) (fun _ => rfl) steps _ _ h'

/-- Each auxiliary transfer preserves the untouched source phase tapes. -/
theorem transfer_stage {g steps : ℕ} (p : Transfer) (externalTapes : Tape → List (Symbol g))
    {a b : TM2.Cfg (fun _ : Fin 3 => Symbol g) Bool (Option (Symbol g))}
    (h : (flip bind (TM2.step (transferProgram g p)))^[steps] (some a) = some b) :
    At steps (transferCfg p externalTapes a) (transferCfg p externalTapes b) := by
  have h' := lift_mem_run Prod.snd (transferWrite (g := g)) (fun v => (reset.1, v))
    (fun _ => rfl) (fun _ _ => rfl) (transferProgram g p) steps a b h
  exact ClockTape.run id id (fun _ => rfl) (ClockTape.threeOrder (transferTapes p) (transfer_injective p))
    (transferLabel p) (transferDone p) (fun k => externalTapes k.val)
    (fun l => liftMemory Prod.snd transferWrite (transferProgram g p l))
    (program g) (fun _ => rfl) steps _ _ h'

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
