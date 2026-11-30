/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedbackCompiler

@[expose] public section


/-! Literal regression for the narrow raw-bank transaction contract and the
default initialization; neither the full controller nor the original `G` is
tested.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Tests.CouplingCPRawFeedback
open Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback
open Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport
open Turing Qatlib.Concepts.BitWordCompiler.CanonicalCodec Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

example : Fintype.card Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.Slot=11 := by decide

example (front : List (Option Bool)) (old : Option Bool) (tail : List (Option Bool))
    (index : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (b : Bool) (hi : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue index=front.length) :
    ∃ last : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.Local, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program
      (TM2.init .reader (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.request (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.ControllerFeedback.bankBits (front++old::tail)) index b).reverse)
      ⟨none,last,Function.update (fun _ => []) .output
        (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.response (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.ControllerFeedback.bankBits (front++some b::tail))).reverse⟩
      (10000*(front.length+index.length+2)*
        (1+(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.request (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.ControllerFeedback.bankBits (front++old::tail)) index b).length)^2) :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.transaction_execution front old tail index b hi

example {q : ℕ} (bank : Fin (2*q+5) → Option Bool)
    (pending : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.ControllerFeedback.Variable q) (b : Bool) :
    ∃ last : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.Local, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program (TM2.init .reader (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pendingRequest bank pending b).reverse)
      ⟨none,last,Function.update (fun _ => []) .output (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pendingResponse bank pending b).reverse⟩
      (10000*((Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.ControllerFeedback.address pending).val+(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.ControllerFeedback.address pending).val.bits.length+2)*
        (1+(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pendingRequest bank pending b).length)^2) :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pending_transaction_execution bank pending b

-- One fixed machine before every q/data/outcome; both time and space, including
-- raw input and full bank output. No supplied work configuration or transcript.
example :
    ∃ (r : ℕ) (N : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (r+1))) (C : ℕ), 0<C ∧
      (∀ (q : ℕ) (bank : Fin (2*q+5) → Option Bool) (pending : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.ControllerFeedback.Variable q) (b : Bool),
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pendingRequest bank pending b) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pendingResponse bank pending b)
          (C*(2*q+6)^3) (C*(2*q+6)^3)) ∧
      (∀ tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N (false::tail).reverse [false]
        (C*(1+(false::tail).length)^2) (C*(1+(false::tail).length)^2)) ∧
      (∀ input : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits, input=[] ∨ input=[true] → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N input [false]
        (C*(1+input.length)^2) (C*(1+input.length)^2)) := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.raw_feedback_machine

example : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pendingResponse (fun _ : Fin 5 => none) (.success (q := 0)) true =
    [true,false,false,false,false,false,false,false,false,true,true] := rfl
example : (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pendingRequest (fun _ : Fin 5 => none) (.success (q := 0)) true).length = 20 := rfl

private abbrev Cfg := TM2.Cfg (fun _ : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.Slot => Bool) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.Label Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.Local
private def work (c : Cfg) : List (List Bool) :=
  [.reader,.bank,.index,.saved,.indexTemp,.markers,.payload,.count,.temporary,.header].map c.stk
private def view (c : Cfg) : Bool × Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits × List Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits := (c.l.isNone,c.stk .output,work c)
private def first (bank index : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (b : Bool) : Cfg := TM2.init .reader (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.request bank index b).reverse

-- Literal raw response is checked in the required reversed terminal stack.
-- The true feedback is read from input, starting from default Local (false).
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 37 (first [false,false,true,false] [] true)).map view=
    some (true,[false,true,true,true,true],List.replicate 10 []) := by decide
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 37 (first [false,false,true,false] [] true)=253 := by decide

-- Framed transfer reversals, positive index with high zero bits, false write.
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 98 (first [false,false,true,true,true,false] [true,false,false] false)).map view=
    some (true,[false,true,false,true,false,false,true],List.replicate 10 []) := by decide
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 98 (first [false,false,true,true,true,false] [true,false,false] false)=1069 := by decide

-- Actual q=0 success slot, canonical index4, ten bank bits and all ten work
-- banks explicitly checked empty, including parser header/count scratch.
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 133 (first (List.replicate 10 false) [false,false,true] true)).map view=
    some (true,[true,true,false,false,false,false,false,false,false,false,true],List.replicate 10 []) := by decide
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 133 (first (List.replicate 10 false) [false,false,true] true)=1910 := by decide

example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 6 (TM2.init .reader [false,true,false,true])).map view=
    some (true,[false],List.replicate 10 []) := by decide
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 6 (TM2.init .reader [false,true,false,true])=35 := by decide
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 3 (TM2.init .reader [])).map view=
    some (true,[false],List.replicate 10 []) := by decide
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 3 (TM2.init .reader [])=10 := by decide
example : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 4 (TM2.init .reader [true])).map view=
    some (true,[false],List.replicate 10 []) := by decide
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.program 4 (TM2.init .reader [true])=14 := by decide

#print axioms Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.transaction_execution
#print axioms Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.inactive_execution
#print axioms Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.missing_execution
#print axioms Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.pending_transaction_execution
#print axioms Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawFeedback.raw_feedback_machine
end Tests.CouplingCPRawFeedback
