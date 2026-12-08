/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Computability.TuringMachine.Computable
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCodeEncoding
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCoeffAlphabet

@[expose] public section

/-!
# A finite scanner for the clock stencil and gate labels

The scanner reads the shared unary endpoint address stream in
[AharonovEtAl2007Adiabatic], Theorem 3.1. A second tape supplies one
fixed-table tag per propagation address in circuit order. The scanner
skips the address values and recognizes the first and last gate from
the position in the label tape.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults
namespace StencilMachine

/-- Four tapes hold the input bits, gate labels, reversed result, and result. -/
inductive Tape where
  | bits | tags | reversed | output
  deriving DecidableEq

/-- The scanner uses exactly its four specified tapes. -/
instance : Fintype Tape where
  elems := {.bits, .tags, .reversed, .output}
  complete k := by cases k <;> simp

/-- A shared finite alphabet distinguishes raw bits, labels and completed stencils. -/
abbrev Symbol (g : ℕ) := Bool ⊕ (Fin g ⊕ ClockLocalRecord (Fin g))

/-- The recorded stencil uses the last part of the alphabet. -/
def record {g : ℕ} (a : ClockLocalRecord (Fin g)) : Symbol g := .inr (.inr a)

/-- The tag tape stores the labels in the order of their propagation terms. -/
def tag {g : ℕ} (a : Fin g) : Symbol g := .inr (.inl a)

/-- Finite control counts up to three tag bits or skips up to three address words.
The Boolean component records whether the next gate is the first. -/
abbrev Label := Option (Bool × (Fin 4 ⊕ Fin 3))

/-- A native scanner statement has a bit of temporary read state plus one gate label. -/
abbrev Memory (g : ℕ) := Option (Symbol g) × Option (Fin g)

/-- Programs use one fixed finite alphabet once the gate count is fixed. -/
abbrev Program (g : ℕ) := TM2.Stmt (fun _ : Tape => Symbol g) Label (Memory g)

/-- Scan the current tag counter with the first-gate flag. -/
def reading (first : Bool) (k : Fin 4) : Label := some (first, .inl k)

/-- Skip the rest of a record, counting the current field in this state. -/
def skipping (first : Bool) (k : Fin 3) : Label := some (first, .inr k)

/-- The program enters the next label with cleared temporary memory. -/
def move {g : ℕ} (l : Label) : Program g :=
  load (fun _ => (none, none)) (goto fun _ => l)

/-- Append a recognized stencil to the reversed output. -/
def emit {g : ℕ} (r : ClockLocalRecord (Fin g)) (l : Label) : Program g :=
  push .reversed (fun _ => record r) (move l)

/-- After a propagation label, choose first, interior, or last
according to the remaining labels. -/
def propRecord {g : ℕ} (first last : Bool) (a : Fin g) : ClockLocalRecord (Fin g) :=
  if first then .first a else if last then .last a else .interior a

/-- Extract a gate label from its disjoint part of the alphabet. -/
def readLabel {g : ℕ} : Option (Symbol g) → Option (Fin g)
  | some (.inr (.inl a)) => some a
  | _ => none

/-- Each terminating tag writes the appropriate stencil. Propagation consumes one gate label. -/
def finishKind {g : ℕ} (first : Bool) (k : Fin 4) : Program g :=
  match k.val with
  | 0 => emit .clockInit (reading first 0)
  | 1 => emit .input (skipping first 0)
  | 2 => emit .clockPenalty (skipping first 0)
  | _ =>
    pop .tags (fun _ a => (none, readLabel a)) <|
      peek .tags (fun m a => (a, m.2)) <|
      branch (fun m => m.2.isSome)
        (push .reversed
          (fun m => record ((m.2.map (propRecord first m.1.isNone)).getD .clockInit))
          (move (skipping false 2)))
        (move (skipping false 2))

/-- The current field count is decremented by one delimiter. -/
def nextField (first : Bool) (k : Fin 3) : Label :=
  if k = 0 then reading first 0 else skipping first ⟨k.val - 1, by omega⟩

/-- A temporary read is the true bit exactly in the raw-bit part of the alphabet. -/
def isTrue {g : ℕ} : Option (Symbol g) → Bool
  | some (.inl true) => true
  | _ => false

/-- Read one bit or restore one stencil per native transition. -/
def program (g : ℕ) : Label → Program g
  | some (first, .inl k) =>
    pop .bits (fun _ b => (b, none)) <|
    branch (fun m => m.1.isNone) (move none) <|
    branch (fun m => isTrue m.1) (move (reading first (k + 1)))
      (finishKind first k)
  | some (first, .inr k) =>
    pop .bits (fun _ b => (b, none)) <|
    branch (fun m => isTrue m.1) (move (skipping first k)) (move (nextField first k))
  | none =>
    pop .reversed (fun _ r => (r, none)) <|
    branch (fun m => m.1.isNone) (load (fun _ => (none, none)) halt) <|
    push .output (fun m => m.1.getD (record .clockInit)) (move none)

/-- The scanner has fixed finite control for each gate alphabet. -/
abbrev machine (g : ℕ) : FinTM2 where
  K := Tape
  k₀ := .bits
  k₁ := .output
  Γ _ := Symbol g
  Λ := Label
  main := reading true 0
  σ := Memory g
  initialState := (none, none)
  m := program g

/-- Assign the scanner tapes explicitly. -/
def contents {g : ℕ} (bits tags rev out : List (Symbol g)) : Tape → List (Symbol g)
  | .bits => bits
  | .tags => tags
  | .reversed => rev
  | .output => out

/-- A scanner configuration before the next bit read. -/
def cfg {g : ℕ} (l : Option Label) (bits tags rev out : List (Symbol g)) : (machine g).Cfg :=
  ⟨l, (none, none), contents bits tags rev out⟩

/-- Count native scanner transitions from one exact machine configuration to another. -/
def At {g : ℕ} (steps : ℕ) (a b : (machine g).Cfg) : Prop :=
  (flip bind (machine g).step)^[steps] (some a) = some b

/-- A single native transition in the counted execution. -/
theorem At.one {g : ℕ} {a b : (machine g).Cfg} (h : (machine g).step a = some b) : At 1 a b := h

/-- Concatenating executions adds their exact step counts. -/
theorem At.append {g m n : ℕ} {a b c : (machine g).Cfg} (h : At m a b) (k : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- Replace the unread bit stream. -/
private theorem upd_bits {g : ℕ} (b t r o v : List (Symbol g)) :
    Function.update (contents b t r o) Tape.bits v = contents v t r o := by
  funext k
  cases k <;> rfl

/-- Replace the unread gate labels. -/
private theorem upd_tags {g : ℕ} (b t r o v : List (Symbol g)) :
    Function.update (contents b t r o) Tape.tags v = contents b v r o := by
  funext k
  cases k <;> rfl

/-- Replace the reversed result. -/
private theorem upd_rev {g : ℕ} (b t r o v : List (Symbol g)) :
    Function.update (contents b t r o) Tape.reversed v = contents b t v o := by
  funext k
  cases k <;> rfl

/-- Replace the final output. -/
private theorem upd_out {g : ℕ} (b t r o v : List (Symbol g)) :
    Function.update (contents b t r o) Tape.output v = contents b t r v := by
  funext k
  cases k <;> rfl

/-- Encode the processed unary fields in the input part of the alphabet. -/
def fields {g : ℕ} (ws : List ℕ) : List (Symbol g) :=
  (ws.flatMap ClockTermCode.unaryWord).map Sum.inl

/-- A true bit while scanning a tag increments its fixed finite counter. -/
theorem read_true {g : ℕ} (first : Bool) (k : Fin 4) (b t r o : List (Symbol g)) :
    At 1 (cfg (some (reading first k)) (.inl true :: b) t r o)
      (cfg (some (reading first (k + 1))) b t r o) := by
  apply At.one
  simp only [FinTM2.step, TM2.step, cfg, reading, program, TM2.stepAux, contents.eq_1,
    List.head?_cons, List.tail_cons, upd_bits, move]
  rfl

/-- Ignore a single true bit of a numerical field. -/
theorem skip_true {g : ℕ} (first : Bool) (k : Fin 3) (b t r o : List (Symbol g)) :
    At 1 (cfg (some (skipping first k)) (.inl true :: b) t r o)
      (cfg (some (skipping first k)) b t r o) := by
  apply At.one
  simp only [FinTM2.step, TM2.step, cfg, skipping, program, TM2.stepAux, contents.eq_1,
    List.head?_cons, List.tail_cons, upd_bits, move]
  rfl

/-- Ignore a delimiter and decrement the field counter. -/
theorem skip_false {g : ℕ} (first : Bool) (k : Fin 3) (b t r o : List (Symbol g)) :
    At 1 (cfg (some (skipping first k)) (.inl false :: b) t r o)
      (cfg (some (nextField first k)) b t r o) := by
  apply At.one
  simp only [FinTM2.step, TM2.step, cfg, skipping, program, TM2.stepAux, contents.eq_1,
    List.head?_cons, List.tail_cons, upd_bits, move]
  rfl

/-- A complete unary numerical word takes exactly one step per bit. -/
theorem skip_word {g : ℕ} (first : Bool) (k : Fin 3) (v : ℕ) (b t r o : List (Symbol g)) :
    At (v + 1) (cfg (some (skipping first k)) (fields [v] ++ b) t r o)
      (cfg (some (nextField first k)) b t r o) := by
  induction v with
  | zero => exact skip_false first k b t r o
  | succ v ih =>
    have h := skip_true first k (fields [v] ++ b) t r o
    have hn : 1 + (v + 1) = v + 1 + 1 := by omega
    simpa only [hn, fields, List.flatMap_singleton, ClockTermCode.unaryWord, List.replicate_succ,
      List.cons_append, List.map_cons] using h.append ih

/-- Kind zero enters the one-bit initial-clock branch. -/
private theorem finish_init {g : ℕ} (first : Bool) :
    finishKind (g := g) first 0 = emit .clockInit (reading first 0) := rfl

/-- Both penalty kind counters enter their single-field branch. -/
private theorem finish_penalty {g : ℕ} (first clock : Bool) :
    finishKind (g := g) first (if clock then 2 else 1) =
      emit (if clock then .clockPenalty else .input) (skipping first 0) := by
  cases clock <;> rfl

/-- A zero kind delimiter emits the initial clock stencil. -/
theorem emit_init {g : ℕ} (first : Bool) (b t r o : List (Symbol g)) :
    At 1 (cfg (some (reading first 0)) (.inl false :: b) t r o)
      (cfg (some (reading first 0)) b t (record .clockInit :: r) o) := by
  apply At.one
  simp only [FinTM2.step, TM2.step, cfg, reading, program, TM2.stepAux, contents.eq_1,
    List.head?_cons, List.tail_cons, upd_bits, Option.isNone_some, Bool.cond_false, isTrue, finish_init, emit, move,
    contents.eq_3, upd_rev]
  rfl

/-- The two penalty delimiters emit their stencil and advance past one field. -/
theorem emit_penalty {g : ℕ} (first clock : Bool) (b t r o : List (Symbol g)) :
    At 1 (cfg (some (reading first (if clock then 2 else 1))) (.inl false :: b) t r o)
      (cfg (some (skipping first 0)) b t
        (record (if clock then .clockPenalty else .input) :: r) o) := by
  apply At.one
  simp only [FinTM2.step, TM2.step, cfg, reading, program, TM2.stepAux, contents.eq_1,
    List.head?_cons, List.tail_cons, upd_bits, Option.isNone_some, Bool.cond_false, isTrue, finish_penalty,
    emit, move, contents.eq_3, upd_rev]
  rfl

/-- At the propagation delimiter the scanner consumes the next source gate label. -/
theorem emit_prop {g : ℕ} (first : Bool) (a : Fin g) (b t r o : List (Symbol g)) :
    At 1 (cfg (some (reading first 3)) (.inl false :: b) (tag a :: t) r o)
      (cfg (some (skipping false 2)) b t
        (record (propRecord first t.head?.isNone a) :: r) o) := by
  apply At.one
  simp only [FinTM2.step, TM2.step, cfg, reading, program, TM2.stepAux, contents.eq_1,
    List.head?_cons, List.tail_cons, upd_bits, Option.isNone_some, Bool.cond_false, isTrue, finishKind, move, contents.eq_2, upd_tags,
    contents.eq_3, upd_rev, readLabel, tag]
  rfl

/-- The empty input starts reversal of the stencil output. -/
theorem end_input {g : ℕ} (first : Bool) (r o : List (Symbol g)) :
    At 1 (cfg (some (reading first 0)) [] [] r o) (cfg (some none) [] [] r o) := by
  apply At.one
  simp only [FinTM2.step, TM2.step, cfg, reading, program, TM2.stepAux, contents.eq_1,
    List.head?_nil, List.tail_nil, upd_bits, move]
  rfl

/-- The second pass restores stencil order and stops after one empty read. -/
theorem restore {g : ℕ} (r o : List (Symbol g)) :
    At (r.length + 1) (cfg (some none) [] [] r o) (cfg none [] [] [] (r.reverse ++ o)) := by
  induction r generalizing o with
  | nil =>
    apply At.one
    simp only [FinTM2.step, TM2.step, cfg, program, TM2.stepAux, contents.eq_3,
      List.head?_nil, List.tail_nil, upd_rev, List.reverse_nil, List.nil_append]
    rfl
  | cons c cs ih =>
    have h : At 1 (cfg (some none) [] [] (c :: cs) o) (cfg (some none) [] [] cs (c :: o)) := by
      apply At.one
      simp only [FinTM2.step, TM2.step, cfg, program, TM2.stepAux, contents.eq_3,
        List.head?_cons, List.tail_cons, upd_rev, contents.eq_4, upd_out, move]
      rfl
    simpa only [List.length_cons, Nat.add_comm 1 (cs.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (c :: o))

end StencilMachine
end Qatlib.Papers.AdiabEquiv04.MainResults
