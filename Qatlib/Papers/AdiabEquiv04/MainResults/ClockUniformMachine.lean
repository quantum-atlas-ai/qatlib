/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPadStages
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFramedMachine

@[expose] public section

/-!
# A finite controller for padding and compiling the endpoint Hamiltonians

For a fixed finite gate alphabet and identity label, this controller
accepts the original circuit encoding and a finite reciprocal accuracy
budget. It executes all the padding stages and the endpoint compiler.
The compiler reads the padded word directly from the physical tape on
which it was written.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
namespace Uniform

/-- The padding and endpoint compiler tapes share one physical layout. -/
abbrev Tape := ClockPad.Tape ⊕ ClockFrame.Tape

/-- Finite control labels for padding, endpoint compilation, and the final halt. -/
abbrev Label := ClockPad.Label ⊕ (ClockFrame.Label ⊕ Unit)

/-- The padded word stays on its physical tape when control moves to the compiler. -/
def compileOrder : Tape ≃ ClockFrame.Tape ⊕ ClockPad.Tape :=
  (Equiv.swap (.inl 11) (.inr inputTape)).trans (Equiv.sumComm _ _)

/-- The pad controller's source tape is the original circuit input tape. -/
def sourceTape : Tape := .inl 0

/-- The unary predecessor is provided separately from the circuit word. -/
def budgetTape : Tape := .inl 6

/-- The address and coefficient frame appears on the endpoint compiler's usual output port. -/
def outputPort : Tape := .inr outputTape

/-- Embed one native compiler control state. -/
def frameLabel (l : ClockFrame.Label) : Label := .inr (.inl l)

/-- Start the endpoint compiler in its ordinary loading state. -/
def compileStart : Label := frameLabel (transferLabel .load false)

/-- The shared program physically halts after the compiler finishes. -/
def finalLabel : Label := .inr (.inr ())

/-- The combined native program retains every exact padding and compiler transition. -/
def program {g : ℕ} (identity : Fin g) :
    Label → TM2.Stmt (fun _ : Tape => Symbol g) Label (Memory g)
  | .inl l => ClockTape.statement id id Sum.inl Sum.inl compileStart
      (liftMemory Prod.snd transferWrite
        (ClockPad.program fallback (tagSymbol identity) isTag RawCoeffCompiler.rawDecode l))
  | .inr (.inl l) => ClockTape.statement id id (fun i => compileOrder.symm (.inl i))
      frameLabel finalLabel (ClockFrame.program g l)
  | .inr (.inr ()) => .halt

/-- For each fixed gate table the controller is a finite native machine. -/
abbrev machine {g : ℕ} (identity : Fin g) : FinTM2 where
  K := Tape
  k₀ := sourceTape
  k₁ := outputPort
  Γ _ := Symbol g
  Λ := Label
  main := .inl ClockPad.startLabel
  σ := Memory g
  initialState := reset
  m := program identity

/-- Each native transition counts in the same fixed finite machine. -/
def At {g : ℕ} (identity : Fin g) (steps : ℕ) (a b : (machine identity).Cfg) : Prop :=
  (flip bind (machine identity).step)^[steps] (some a) = some b

/-- Consecutive stages of the combined machine add their exact counts. -/
theorem At.append {g : ℕ} {identity : Fin g} {m n : ℕ} {a b c : (machine identity).Cfg}
    (h : At identity m a b) (k : At identity n b c) : At identity (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- Preprocessing uses the shared symbol register, with the other registers untouched. -/
def padCfg {g : ℕ} (identity : Fin g)
    (p : TM2.Cfg (fun _ : ClockPad.Tape => Symbol g) ClockPad.Label (Option (Symbol g))) :
    (machine identity).Cfg :=
  ClockTape.configuration id (Equiv.refl Tape) Sum.inl compileStart (fun _ => [])
    (liftMemCfg (fun v => (reset.1, v)) p)

/-- The original circuit word and unary reciprocal budget are the two inputs. -/
def initial {g : ℕ} (identity : Fin g) (word : List (Symbol g)) (q : ℕ) : (machine identity).Cfg :=
  padCfg identity (ClockPad.inputCfg fallback word q)

/-- The compiler accesses the same physical word and leaves the work tapes alone. -/
def compCfg {g : ℕ} (identity : Fin g) (ext : ClockPad.Tape → List (Symbol g))
    (p : (ClockFrame.machine g).Cfg) : (machine identity).Cfg :=
  ClockTape.configuration id compileOrder frameLabel finalLabel ext p

/-- The padding controller's unused tapes survive the compiler unchanged. -/
def spare {g : ℕ} (p : ClockPad.Tape → List (Symbol g)) : ClockPad.Tape → List (Symbol g) :=
  fun i => if i = 11 then [] else p i

/-- The terminal layout exposes the endpoint frame on its designated output tape. -/
def terminal {g : ℕ} (identity : Fin g) (ext : ClockPad.Tape → List (Symbol g))
    (out : List (Symbol g)) : (machine identity).Cfg :=
  { compCfg identity ext (haltList (ClockFrame.machine g) out) with l := none }

/-- Lift the verified padding execution into the combined controller. -/
theorem pad_stage {g : ℕ} (identity : Fin g) {steps : ℕ}
    {a b : TM2.Cfg (fun _ : ClockPad.Tape => Symbol g) ClockPad.Label (Option (Symbol g))}
    (h : ClockPad.At fallback (tagSymbol identity) isTag RawCoeffCompiler.rawDecode steps a b) :
    At identity steps (padCfg identity a) (padCfg identity b) := by
  have h' := lift_mem_run Prod.snd (transferWrite (g := g)) (fun v => (reset.1, v))
    (fun _ => rfl) (fun _ _ => rfl)
    (ClockPad.program fallback (tagSymbol identity) isTag RawCoeffCompiler.rawDecode) steps a b h
  exact ClockTape.run id id (fun _ => rfl) (Equiv.refl Tape) Sum.inl compileStart (fun _ => [])
    _ (program identity) (fun _ => rfl) steps _ _ h'

/-- Lift the verified framed compiler execution without modifying its input or time bound. -/
theorem frame_stage {g : ℕ} (identity : Fin g) (ext : ClockPad.Tape → List (Symbol g))
    {steps : ℕ} {a b : (ClockFrame.machine g).Cfg}
    (h : ClockFrame.At steps a b) :
    At identity steps (compCfg identity ext a) (compCfg identity ext b) :=
  ClockTape.run id id (fun _ => rfl) compileOrder frameLabel finalLabel ext
    (ClockFrame.program g) (program identity) (fun _ => rfl) steps a b h

/-- The old compiler's input tape is the physical output tape of the padding controller. -/
theorem handoff {g : ℕ} (identity : Fin g) (rest pair word : List (Symbol g)) (q : ℕ) :
    let cfg := ClockPad.outputCfg fallback (tagSymbol identity) rest pair word q
    padCfg identity cfg =
      compCfg identity (spare cfg.stk) (initList (ClockFrame.machine g) word) := by
  intro cfg
  unfold padCfg compCfg ClockTape.configuration liftMemCfg
  congr 1
  funext t
  cases t with
  | inl i =>
    by_cases hi : i = 11
    · subst i
      simp [compileOrder, ClockTape.tapes, initList, cfg,
        ClockPad.outputCfg, ClockPad.flat, ClockPad.words]
    · simp [compileOrder, Equiv.swap_apply_def, ClockTape.tapes, spare, hi]
  | inr i =>
    by_cases hi : i = inputTape
    · subst i
      simp [compileOrder, ClockTape.tapes, spare]
    · simp [compileOrder, Equiv.swap_apply_def, ClockTape.tapes, initList, hi]

/-- At the controller's final label one extra native step halts the combined machine. -/
theorem finish {g : ℕ} (identity : Fin g) (ext : ClockPad.Tape → List (Symbol g))
    (out : List (Symbol g)) :
    At identity 1 (compCfg identity ext (haltList (ClockFrame.machine g) out))
      (terminal identity ext out) := rfl

/-- Reading the designated output tape after halting gives the complete framed description. -/
theorem terminal_word {g : ℕ} (identity : Fin g) (ext : ClockPad.Tape → List (Symbol g))
    (out : List (Symbol g)) : (terminal identity ext out).stk outputPort = out := by
  have hd : outputTape ≠ inputTape := by intro h; cases h
  simp [terminal, compCfg, compileOrder, Equiv.swap_apply_def, ClockTape.configuration,
    ClockTape.tapes, haltList, outputPort, hd]

end Uniform

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
