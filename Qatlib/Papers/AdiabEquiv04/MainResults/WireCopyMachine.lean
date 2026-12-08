/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.FinCases
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireCmpMachine

@[expose] public section

/-!
# Copying one marked wire field on a finite machine

The parser copies only the addressed field, preserving the source
word and any trailing fields. Its bit cost is linear in the field
length, regardless of the binary number represented.
-/

set_option autoImplicit false

open Turing
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

namespace NativeCopy

/-- The finite memory keeps a presence flag and one bit. -/
def save (b : Option Bool) : NativeCmp.Memory := (b.isSome, b.getD false, false)

/-- Move the marked field into a temporary reversed stack, then
place its bits onto the source and destination in reading order. -/
def program : Bool → TM2.Stmt (fun _ : Fin 3 => Bool) Bool NativeCmp.Memory
  | false =>
    pop 0 (fun _ b => save b) <|
      branch (fun s => s.2.1)
        (push 1 (fun _ => true) <|
          pop 0 (fun _ b => save b) <|
            push 1 (fun s => s.2.1) <|
              load (fun _ => save none) (goto (fun _ => false)))
        (push 1 (fun _ => false) <|
          load (fun _ => save none) (goto (fun _ => true)))
  | true =>
    pop 1 (fun _ b => save b) <|
      branch (fun s => s.1)
        (push 0 (fun s => s.2.1) <|
          push 2 (fun s => s.2.1) <|
            load (fun _ => save none) (goto (fun _ => true))) halt

/-- Three finite stacks are enough to copy one field. -/
abbrev machine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := NativeCmp.Memory
  initialState := save none
  m := program

/-- Expose source, temporary, and destination stacks in order. -/
def contents (source scratch dest : List Bool) (i : Fin 3) : List Bool :=
  if i = 0 then source else if i = 1 then scratch else dest

/-- An execution state whose finite memory starts at its reset value. -/
def cfg (label : Option Bool) (source scratch dest : List Bool) : machine.Cfg :=
  ⟨label, save none, contents source scratch dest⟩

/-- Exact transition count in the native field copier. -/
def At (steps : ℕ) (a b : machine.Cfg) : Prop :=
  (flip bind machine.step)^[steps] (some a) = some b

/-- Lift one native transition to its exact execution relation. -/
theorem At.one {a b : machine.Cfg} (h : machine.step a = some b) : At 1 a b := h

/-- Consecutive executions add their native transition counts. -/
theorem At.append {m n : ℕ} {a b c : machine.Cfg} (h : At m a b) (g : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, g]

/-- Updating the source leaves the temporary and destination stacks intact. -/
private theorem upd_source (s t o u : List Bool) :
    Function.update (contents s t o) 0 u = contents u t o := by
  funext k
  fin_cases k <;> rfl

/-- Updating the temporary stack leaves the original and destination intact. -/
private theorem upd_temp (s t o u : List Bool) :
    Function.update (contents s t o) 1 u = contents s u o := by
  funext k
  fin_cases k <;> rfl

/-- Updating the destination preserves the source and temporary stacks. -/
private theorem upd_dest (s t o u : List Bool) :
    Function.update (contents s t o) 2 u = contents s t u := by
  funext k
  fin_cases k <;> rfl

attribute [local simp] cfg save FinTM2.step program Turing.TM2.step Turing.TM2.stepAux
  upd_source upd_temp upd_dest contents keyCode

local macro "copy_step" : tactic => `(tactic| (apply At.one; simp; rfl))

/-- Collect only the marked field and leave the unread source suffix intact. -/
private theorem collect (key : Key) (source scratch dest : List Bool) :
    At (key.length + 1)
      (cfg (some false) (keyCode key ++ source) scratch dest)
      (cfg (some true) source ((keyCode key).reverse ++ scratch) dest) := by
  induction key generalizing scratch with
  | nil => copy_step
  | cons b key ih =>
    have h : At 1 (cfg (some false) (keyCode (b :: key) ++ source) scratch dest)
        (cfg (some false) (keyCode key ++ source) (b :: true :: scratch) dest) := by
      copy_step
    simpa only [List.length_cons, Nat.add_comm 1 (key.length + 1), keyCode,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using
      h.append (ih (b :: true :: scratch))

/-- Restore the stack order into both the source and the destination. -/
private theorem restore (scratch source dest : List Bool) :
    At (scratch.length + 1)
      (cfg (some true) source scratch dest)
      (cfg none (scratch.reverse ++ source) [] (scratch.reverse ++ dest)) := by
  induction scratch generalizing source dest with
  | nil => copy_step
  | cons b scratch ih =>
    have h : At 1 (cfg (some true) source (b :: scratch) dest)
        (cfg (some true) (b :: source) scratch (b :: dest)) := by
      copy_step
    simpa only [List.length_cons, Nat.add_comm 1 (scratch.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using
      h.append (ih (b :: source) (b :: dest))

/-- The actual finite machine copies a binary field in a linear count
of native transitions, leaving the original field and tails intact. -/
theorem copies (key : Key) (source dest : List Bool) :
    At (3 * key.length + 3)
      (cfg (some false) (keyCode key ++ source) [] dest)
      (cfg none (keyCode key ++ source) [] (keyCode key ++ dest)) := by
  have h := collect key source [] dest
  rw [List.append_nil] at h
  have g := restore (keyCode key).reverse source dest
  rw [List.length_reverse, List.reverse_reverse, key_size] at g
  convert h.append g using 1
  omega

end NativeCopy

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
