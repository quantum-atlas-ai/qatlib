/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Card
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFourPorts
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingCount
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPairPrefix

@[expose] public section

/-!
# A shared finite controller for identity padding

Each computation stage occupies its designated tapes. Halting a stage
transfers control directly to the next one. The source tape and unary
accuracy tape are initially populated, and the controller writes its
fixed markers before inspecting either input.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockPad

/-- Physical tape addresses of the identity-padding machine. -/
abbrev Tape := Fin 14

/-- An order-preserving transfer of a tag prefix or complete word. -/
inductive Move
  | load | wireFront | idFront | tagFront
  deriving DecidableEq

/-- A copy preserving the original word for a later stage. -/
inductive Copy
  | tags | wires | pads
  deriving DecidableEq

/-- A repeat operation with a corresponding source word and counter. -/
inductive Repeat
  | budget | count | address | identity
  deriving DecidableEq

/-- The controller has only four move stages. -/
instance : Fintype Move where
  elems := {.load, .wireFront, .idFront, .tagFront}
  complete m := by cases m <;> simp

/-- The controller has only three copy stages. -/
instance : Fintype Copy where
  elems := {.tags, .wires, .pads}
  complete m := by cases m <;> simp

/-- The controller has only four repeat stages. -/
instance : Fintype Repeat where
  elems := {.budget, .count, .address, .identity}
  complete m := by cases m <;> simp

/-- The active stage together with its finite internal control state. -/
abbrev Label :=
  (Move × Bool) ⊕ ((Copy × Bool) ⊕ ((Repeat × Option Bool) ⊕ (ClockPairPrefix.Label ⊕ Bool)))

/-- Choose the source and destination ports while sharing one scratch tape. -/
def ports (source dest : Tape) : Fin 3 → Tape :=
  fun i => if i = 0 then source else if i = 1 then 1 else dest

/-- The physical move ports in stage order. -/
def movePorts : Move → Fin 3 → Tape
  | .load => ports 0 2
  | .wireFront => ports 0 11
  | .idFront => ports 13 11
  | .tagFront => ports 2 11

/-- The physical copy ports in stage order. -/
def copyPorts : Copy → Fin 3 → Tape
  | .tags => ports 2 3
  | .wires => ports 0 4
  | .pads => ports 9 10

/-- The restartable copy loop operates on these three addresses. -/
def repeatPorts : Repeat → Fin 3 → Tape
  | .budget => ports 7 8
  | .count => ports 8 9
  | .address => ports 5 11
  | .identity => ports 12 13

/-- The two wire keys are read from a copy, leaving the original word on its own tape. -/
def pairPorts : Fin 3 → Tape := ports 4 5

/-- Every move stage uses distinct tapes. -/
theorem move_ports (m : Move) : Function.Injective (movePorts m) := by
  cases m <;> decide

/-- Every copy stage uses distinct tapes. -/
theorem copy_ports (m : Copy) : Function.Injective (copyPorts m) := by
  cases m <;> decide

/-- Every repeat stage has three distinct copy ports. -/
theorem repeat_ports (m : Repeat) : Function.Injective (repeatPorts m) := by
  cases m <;> decide

/-- The first-pair reader uses distinct source, buffer and destination tapes. -/
theorem pair_ports : Function.Injective pairPorts := by decide

/-- Each repeat-stage counter is separate from its three copy ports. -/
def counter : (m : Repeat) → ClockTape.Unused (repeatPorts m)
  | .budget => ⟨6, by decide⟩
  | .count => ⟨3, by decide⟩
  | .address => ⟨9, by decide⟩
  | .identity => ⟨10, by decide⟩

/-- Label a move phase. -/
def moveLabel (m : Move) (b : Bool) : Label := .inl (m, b)

/-- Label a copy phase. -/
def copyLabel (m : Copy) (b : Bool) : Label := .inr (.inl (m, b))

/-- Label a repeat phase. -/
def repLabel (m : Repeat) (b : Option Bool) : Label := .inr (.inr (.inl (m, b)))

/-- Label the first-pair reader. -/
def pairLabel (b : ClockPairPrefix.Label) : Label := .inr (.inr (.inr (.inl b)))

/-- Initial label before the machine has written its constant seeds. -/
def startLabel : Label := .inr (.inr (.inr (.inr false)))

/-- Label which ends the execution after all three output sections are assembled. -/
def finishLabel : Label := .inr (.inr (.inr (.inr true)))

/-- Start the next phase after the move has finished. -/
def moveDone : Move → Label
  | .load => copyLabel .tags false
  | .wireFront => moveLabel .idFront false
  | .idFront => moveLabel .tagFront false
  | .tagFront => finishLabel

/-- Start the next phase after the copy has finished. -/
def copyDone : Copy → Label
  | .tags => copyLabel .wires false
  | .wires => pairLabel (some (true, false))
  | .pads => repLabel .address none

/-- Start the next phase after the native repeat loop has finished. -/
def repDone : Repeat → Label
  | .budget => repLabel .count none
  | .count => copyLabel .pads false
  | .address => repLabel .identity none
  | .identity => moveLabel .wireFront false

/-- The loader recognizes tags while the final phases move complete words. -/
def accept {A : Type} (isTag : A → Bool) : Move → A → Bool
  | .load => isTag
  | _ => fun _ => true

/-- A single program connects all padding operations on their fixed tape addresses. -/
def program {A : Type} (marker identity : A) (isTag isMark : A → Bool) :
    Label → TM2.Stmt (fun _ : Tape => A) Label (Option A)
  | .inl (m, b) =>
    ClockTape.statement id id (movePorts m) (moveLabel m) (moveDone m)
      (ClockPrefix.program marker (accept isTag m) b)
  | .inr (.inl (m, b)) =>
    ClockTape.statement id id (copyPorts m) (copyLabel m) (copyDone m) (ClockCopy.program marker b)
  | .inr (.inr (.inl (m, b))) =>
    ClockTape.statement id id (ClockTape.repeatPort (repeatPorts m) (counter m))
      (repLabel m) (repDone m) (ClockRepeat.program marker b)
  | .inr (.inr (.inr (.inl b))) =>
    ClockTape.statement id id pairPorts pairLabel (repLabel .budget none)
      (ClockPairPrefix.program marker isMark b)
  | .inr (.inr (.inr (.inr false))) =>
    push 7 (fun _ => marker) <| push 7 (fun _ => marker) <|
    push 8 (fun _ => marker) <| push 12 (fun _ => identity) (goto fun _ => moveLabel .load false)
  | .inr (.inr (.inr (.inr true))) => halt

/-- The combined padding stages count exact transitions. -/
def At {A : Type} (marker identity : A) (isTag isMark : A → Bool) (steps : ℕ)
    (a b : TM2.Cfg (fun _ : Tape => A) Label (Option A)) : Prop :=
  (flip bind (TM2.step (program marker identity isTag isMark)))^[steps] (some a) = some b

/-- Consecutive executions of the combined program add their exact counts. -/
theorem At.append {A : Type} {marker identity : A} {isTag isMark : A → Bool} {m n : ℕ}
    {a b c : TM2.Cfg (fun _ : Tape => A) Label (Option A)}
    (h : At marker identity isTag isMark m a b) (k : At marker identity isTag isMark n b c) :
    At marker identity isTag isMark (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockPad
