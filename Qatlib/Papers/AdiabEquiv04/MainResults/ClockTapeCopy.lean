/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Preserve the endpoint address list when the stencil pass consumes it

A two-pass copy preserves the original address tape and gives a second
copy to the coefficient pass. Both copies retain their original reading
order, and the number of native transitions is linear in the tape length.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockCopy

/-- The read pass reverses the source and the write pass restores it on both tapes. -/
def program {A : Type} (default : A) : Bool → TM2.Stmt (fun _ : Fin 3 => A) Bool (Option A)
  | false =>
    pop 0 (fun _ a => a) <|
      branch Option.isNone (goto fun _ => true) <|
        push 1 (fun a => a.getD default) (load (fun _ => none) (goto fun _ => false))
  | true =>
    pop 1 (fun _ a => a) <|
      branch Option.isNone halt <|
        push 0 (fun a => a.getD default) <|
          push 2 (fun a => a.getD default) (load (fun _ => none) (goto fun _ => true))

/-- The three tapes and their contents. -/
def tapes {A : Type} (source reverse dest : List A) : Fin 3 → List A :=
  fun i => if i = 0 then source else if i = 1 then reverse else dest

/-- Both passes start each step without a saved symbol. -/
def cfg {A : Type} (l : Option Bool) (source reverse dest : List A) :
    TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A) :=
  ⟨l, none, tapes source reverse dest⟩

/-- Count the exact transitions of the copier. -/
def At {A : Type} (default : A) (steps : ℕ)
    (a b : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)) : Prop :=
  (flip bind (TM2.step (program default)))^[steps] (some a) = some b

/-- One transition gives an exact count of one. -/
theorem At.one {A : Type} {default : A} {a b : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)}
    (h : TM2.step (program default) a = some b) : At default 1 a b := h

/-- Consecutive copier runs add their exact step counts. -/
theorem At.append {A : Type} {default : A} {m n : ℕ}
    {a b c : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)}
    (h : At default m a b) (k : At default n b c) : At default (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- Changing the source preserves the temporary and destination stacks. -/
private theorem upd₀ {A : Type} (s r d v : List A) :
    Function.update (tapes s r d) 0 v = tapes v r d := by
  funext i
  fin_cases i <;> rfl

/-- Changing the temporary stack preserves the source and destination. -/
private theorem upd₁ {A : Type} (s r d v : List A) :
    Function.update (tapes s r d) 1 v = tapes s v d := by
  funext i
  fin_cases i <;> rfl

/-- Changing the destination preserves the source and temporary stack. -/
private theorem upd₂ {A : Type} (s r d v : List A) :
    Function.update (tapes s r d) 2 v = tapes s r v := by
  funext i
  fin_cases i <;> rfl

/-- Read the source symbols and one final empty slot. -/
private theorem collect {A : Type} (default : A) (s r d : List A) :
    At default (s.length + 1) (cfg (some false) s r d) (cfg (some true) [] (s.reverse ++ r) d) := by
  induction s generalizing r with
  | nil =>
    apply At.one
    simp only [TM2.step, cfg, program, TM2.stepAux, List.reverse_nil, List.nil_append, upd₀]
    rfl
  | cons head s ih =>
    have h : At default 1 (cfg (some false) (head :: s) r d) (cfg (some false) s (head :: r) d) := by
      apply At.one
      simp only [TM2.step, cfg, program, TM2.stepAux, upd₀, upd₁]
      rfl
    simpa only [List.length_cons, Nat.add_comm 1 (s.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (head :: r))

/-- Restore the symbol order while writing an identical destination stream. -/
private theorem restore {A : Type} (default : A) (r s d : List A) :
    At default (r.length + 1) (cfg (some true) s r d) (cfg none (r.reverse ++ s) [] (r.reverse ++ d)) := by
  induction r generalizing s d with
  | nil =>
    apply At.one
    simp only [TM2.step, cfg, program, TM2.stepAux, List.reverse_nil, List.nil_append, upd₁]
    rfl
  | cons head r ih =>
    have h : At default 1 (cfg (some true) s (head :: r) d) (cfg (some true) (head :: s) r (head :: d)) := by
      apply At.one
      simp only [TM2.step, cfg, program, TM2.stepAux, upd₀, upd₁, upd₂]
      rfl
    simpa only [List.length_cons, Nat.add_comm 1 (r.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (head :: s) (head :: d))

/-- Copy an entire stream in two transitions per symbol and two empty reads. -/
theorem runs {A : Type} (default : A) (source dest : List A) :
    At default (2 * source.length + 2) (cfg (some false) source [] dest)
      (cfg none source [] (source ++ dest)) := by
  have h₁ := collect default source [] dest
  have h₂ := restore default source.reverse [] dest
  rw [List.append_nil] at h₁
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  have hn : (source.length + 1) + (source.length + 1) = 2 * source.length + 2 := by omega
  exact hn ▸ h₁.append h₂

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockCopy
