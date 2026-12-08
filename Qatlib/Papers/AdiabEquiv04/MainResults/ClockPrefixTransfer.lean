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
# Move a typed prefix without changing its order

The same finite transfer loads the gate labels from the input prefix
and places the address prefix before the coefficients at final output.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockPrefix

/-- Collect the accepted prefix and restore its order in front of the destination. -/
def program {A : Type} (fallback : A) (accept : A → Bool) :
    Bool → TM2.Stmt (fun _ : Fin 3 => A) Bool (Option A)
  | false =>
    peek 0 (fun _ a => a) <|
      branch (fun a => a.any accept)
        (pop 0 (fun _ a => a) <|
          push 1 (fun a => a.getD fallback) (load (fun _ => none) (goto fun _ => false)))
        (load (fun _ => none) (goto fun _ => true))
  | true =>
    pop 1 (fun _ a => a) <|
      branch Option.isNone halt <|
        push 2 (fun a => a.getD fallback) (load (fun _ => none) (goto fun _ => true))

/-- Display the source, reverse stack, and destination in address order. -/
def tapes {A : Type} (s q d : List A) : Fin 3 → List A :=
  fun i => if i = 0 then s else if i = 1 then q else d

/-- A prefix-transfer configuration with cleared transient memory. -/
def cfg {A : Type} (l : Option Bool) (s q d : List A) :
    TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A) :=
  ⟨l, none, tapes s q d⟩

/-- Exact native steps of the selected prefix-transfer program. -/
def At {A : Type} (fallback : A) (accept : A → Bool) (steps : ℕ)
    (a b : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)) : Prop :=
  (flip bind (TM2.step (program fallback accept)))^[steps] (some a) = some b

/-- One move counts as one native step. -/
theorem At.one {A : Type} {fallback : A} {accept : A → Bool}
    {a b : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)}
    (h : TM2.step (program fallback accept) a = some b) : At fallback accept 1 a b := h

/-- Consecutive prefix-transfer runs add their step counts. -/
theorem At.append {A : Type} {fallback : A} {accept : A → Bool} {m n : ℕ}
    {a b c : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)}
    (h : At fallback accept m a b) (k : At fallback accept n b c) :
    At fallback accept (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- Updating the source preserves the other tape contents. -/
private theorem upd₀ {A : Type} (s q d v : List A) :
    Function.update (tapes s q d) 0 v = tapes v q d := by
  funext i
  fin_cases i <;> rfl

/-- Updating the reverse tape preserves the other tape contents. -/
private theorem upd₁ {A : Type} (s q d v : List A) :
    Function.update (tapes s q d) 1 v = tapes s v d := by
  funext i
  fin_cases i <;> rfl

/-- Updating the destination preserves the other tape contents. -/
private theorem upd₂ {A : Type} (s q d v : List A) :
    Function.update (tapes s q d) 2 v = tapes s q v := by
  funext i
  fin_cases i <;> rfl

/-- Reading the source selects the first tape word. -/
private theorem tape₀ {A : Type} (s q d : List A) : tapes s q d 0 = s := rfl

/-- Reading the reverse tape selects the second tape word. -/
private theorem tape₁ {A : Type} (s q d : List A) : tapes s q d 1 = q := rfl

/-- Reading the destination selects the third tape word. -/
private theorem tape₂ {A : Type} (s q d : List A) : tapes s q d 2 = d := rfl

/-- Collect exactly the accepted prefix, stopping before the first rejected symbol. -/
private theorem collect {A : Type} (fallback : A) (accept : A → Bool) (p s q d : List A)
    (hp : ∀ x ∈ p, accept x = true) (hs : s.head?.any accept = false) :
    At fallback accept (p.length + 1) (cfg (some false) (p ++ s) q d)
      (cfg (some true) s (p.reverse ++ q) d) := by
  induction p generalizing q with
  | nil =>
    apply At.one
    simp only [TM2.step, cfg, program, TM2.stepAux, List.nil_append, List.reverse_nil,
      tape₀, hs, Bool.cond_false]
  | cons x p ih =>
    have hx := hp x List.mem_cons_self
    have h : At fallback accept 1 (cfg (some false) ((x :: p) ++ s) q d)
        (cfg (some false) (p ++ s) (x :: q) d) := by
      apply At.one
      simp only [TM2.step, cfg, program, TM2.stepAux, List.cons_append, tape₀, List.head?_cons,
        Option.any_some, hx, Bool.cond_true, List.tail_cons, upd₀, tape₁, upd₁]
      rfl
    simpa only [List.length_cons, Nat.add_comm 1 (p.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using
      h.append (ih (x :: q) (fun y hy => hp y (List.mem_cons_of_mem x hy)))

/-- Reverse the collected prefix onto the destination. -/
private theorem restore {A : Type} (fallback : A) (accept : A → Bool) (q s d : List A) :
    At fallback accept (q.length + 1) (cfg (some true) s q d)
      (cfg none s [] (q.reverse ++ d)) := by
  induction q generalizing d with
  | nil =>
    apply At.one
    simp only [TM2.step, cfg, program, TM2.stepAux, tape₁, List.head?_nil, List.tail_nil,
      upd₁, List.reverse_nil, List.nil_append]
    rfl
  | cons x q ih =>
    have h : At fallback accept 1 (cfg (some true) s (x :: q) d)
        (cfg (some true) s q (x :: d)) := by
      apply At.one
      simp only [TM2.step, cfg, program, TM2.stepAux, tape₁, List.head?_cons, List.tail_cons, upd₁,
        Option.isNone_some, Bool.cond_false, tape₂, upd₂]
      rfl
    simpa only [List.length_cons, Nat.add_comm 1 (q.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (x :: d))

/-- Move an accepted prefix in two transitions per symbol and two boundary checks. -/
theorem runs {A : Type} (fallback : A) (accept : A → Bool) (front source dest : List A)
    (hp : ∀ x ∈ front, accept x = true) (hs : source.head?.any accept = false) :
    At fallback accept (2 * front.length + 2) (cfg (some false) (front ++ source) [] dest)
      (cfg none source [] (front ++ dest)) := by
  have h₁ := collect fallback accept front source [] dest hp hs
  have h₂ := restore fallback accept front.reverse source dest
  rw [List.append_nil] at h₁
  rw [List.length_reverse, List.reverse_reverse] at h₂
  have hn : (front.length + 1) + (front.length + 1) = 2 * front.length + 2 := by omega
  exact hn ▸ h₁.append h₂

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockPrefix
