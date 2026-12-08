/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

/-!
# Exact composition of Boolean stack compiler stages

An addressed circuit compiler runs multiple finite stack-machine
stages. A stage can use selected stacks in a larger machine and
continue at a specified label when it halts. This file proves that
adding the unused stacks and the continuation preserves the stage's
exact count of native transitions.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Relabel a Boolean stack statement and replace its halt with a
specified continuation label. -/
def extendBoolStatement {A B L M V : Type} (stack : A → B) (label : L → M) (next : M) :
    TM2.Stmt (fun _ : A => Bool) L V → TM2.Stmt (fun _ : B => Bool) M V
  | .push a f rest => .push (stack a) f (extendBoolStatement stack label next rest)
  | .peek a f rest => .peek (stack a) f (extendBoolStatement stack label next rest)
  | .pop a f rest => .pop (stack a) f (extendBoolStatement stack label next rest)
  | .load f rest => .load f (extendBoolStatement stack label next rest)
  | .branch f yes no =>
    .branch f (extendBoolStatement stack label next yes) (extendBoolStatement stack label next no)
  | .goto f => .goto (label ∘ f)
  | .halt => .goto (fun _ => next)

/-- Place the stage's stacks and the spectator stacks in the
larger machine's chosen stack order. -/
def extendBoolStacks {A B E : Type}
    (order : B ≃ A ⊕ E) (stage : A → List Bool) (extra : E → List Bool) : B → List Bool :=
  fun b => (order b).elim stage extra

/-- A write to a stage stack has exactly the corresponding effect after
placing the stacks in the larger machine's chosen order. -/
theorem extend_bool_stacks_update {A B E : Type} [DecidableEq A] [DecidableEq B]
    (order : B ≃ A ⊕ E) (stage : A → List Bool) (extra : E → List Bool)
    (a : A) (v : List Bool) :
    Function.update (extendBoolStacks order stage extra) (order.symm (.inl a)) v =
      extendBoolStacks order (Function.update stage a v) extra := by
  funext b
  by_cases h : b = order.symm (.inl a)
  · subst b
    simp [extendBoolStacks]
  · rw [Function.update_of_ne h]
    cases hb : order b with
    | inr e => simp [extendBoolStacks, hb]
    | inl c =>
      have hc : c ≠ a := by
        intro hca
        apply h
        apply order.injective
        simp only [hb, Equiv.apply_symm_apply, hca]
      simp [extendBoolStacks, hb, Function.update_of_ne hc]

/-- Interpret a running configuration in the larger machine. The
stage halt configuration starts the next stage. -/
def extendBoolConfiguration {A B E L M V : Type}
    (order : B ≃ A ⊕ E) (label : L → M) (next : M) (extra : E → List Bool)
    (c : TM2.Cfg (fun _ : A => Bool) L V) : TM2.Cfg (fun _ : B => Bool) M V :=
  ⟨some (c.l.elim next label), c.var, extendBoolStacks order c.stk extra⟩

/-- All primitive operations of a stage commute with the stack
embedding. Unaddressed stacks are preserved. -/
private theorem extend_bool_step_aux {A B E L M V : Type} [DecidableEq A] [DecidableEq B]
    (order : B ≃ A ⊕ E) (label : L → M) (next : M) (extra : E → List Bool)
    (q : TM2.Stmt (fun _ : A => Bool) L V) (v : V) (S : A → List Bool) :
    TM2.stepAux (extendBoolStatement (fun a => order.symm (.inl a)) label next q)
      v (extendBoolStacks order S extra) =
      extendBoolConfiguration order label next extra (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push a f rest ih =>
    have hlook : extendBoolStacks order S extra (order.symm (.inl a)) = S a := by
      simp [extendBoolStacks]
    simp only [extendBoolStatement, TM2.stepAux, hlook, extend_bool_stacks_update, ih]
  | peek a f rest ih =>
    simp only [extendBoolStatement, TM2.stepAux, extendBoolStacks, Equiv.apply_symm_apply,
      Sum.elim_inl, ih]
  | pop a f rest ih =>
    have hlook : extendBoolStacks order S extra (order.symm (.inl a)) = S a := by
      simp [extendBoolStacks]
    simp only [extendBoolStatement, TM2.stepAux, hlook, extend_bool_stacks_update, ih]
  | load f rest ih =>
    simp only [extendBoolStatement, TM2.stepAux, ih]
  | branch f yes no ihYes ihNo =>
    cases hv : f v <;> simp only [extendBoolStatement, TM2.stepAux, hv, Bool.cond_false,
      Bool.cond_true, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

/-- A transition of the isolated stage is one transition of the
assembled machine, including the transition to its continuation. -/
theorem extend_bool_step {A B E L M V : Type} [DecidableEq A] [DecidableEq B]
    (order : B ≃ A ⊕ E) (label : L → M) (next : M) (extra : E → List Bool)
    (program : L → TM2.Stmt (fun _ : A => Bool) L V)
    (large : M → TM2.Stmt (fun _ : B => Bool) M V)
    (h : ∀ l, large (label l) =
      extendBoolStatement (fun a => order.symm (.inl a)) label next (program l))
    (a b : TM2.Cfg (fun _ : A => Bool) L V) (hs : TM2.step program a = some b) :
    TM2.step large (extendBoolConfiguration order label next extra a) =
      some (extendBoolConfiguration order label next extra b) := by
  obtain ⟨la, va, sa⟩ := a
  cases la with
  | none => simp at hs
  | some l =>
    change some (TM2.stepAux (program l) va sa) = some b at hs
    obtain rfl := Option.some.inj hs
    change some (TM2.stepAux (large (label l)) va (extendBoolStacks order sa extra)) = _
    rw [h l, extend_bool_step_aux]

/-- The exact transition count of a stage is preserved when it runs in
the assembled machine. -/
theorem extend_bool_execution {A B E L M V : Type} [DecidableEq A] [DecidableEq B]
    (order : B ≃ A ⊕ E) (label : L → M) (next : M) (extra : E → List Bool)
    (program : L → TM2.Stmt (fun _ : A => Bool) L V)
    (large : M → TM2.Stmt (fun _ : B => Bool) M V)
    (h : ∀ l, large (label l) =
      extendBoolStatement (fun a => order.symm (.inl a)) label next (program l))
    (steps : ℕ) (a b : TM2.Cfg (fun _ : A => Bool) L V)
    (hrun : (flip bind (TM2.step program))^[steps] (some a) = some b) :
    (flip bind (TM2.step large))^[steps] (some (extendBoolConfiguration order label next extra a)) =
      some (extendBoolConfiguration order label next extra b) := by
  have hnone (n : ℕ) : (flip bind (TM2.step program))^[n] none = none := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, show flip bind (TM2.step program) none = none from rfl, ih]
  induction steps generalizing a with
  | zero =>
    obtain rfl := Option.some.inj hrun
    rfl
  | succ steps ih =>
    rw [Function.iterate_succ_apply] at hrun ⊢
    change (flip bind (TM2.step program))^[steps] (TM2.step program a) = some b at hrun
    change (flip bind (TM2.step large))^[steps]
      (TM2.step large (extendBoolConfiguration order label next extra a)) = _
    cases hs : TM2.step program a with
    | none =>
      rw [hs, hnone] at hrun
      simp at hrun
    | some c =>
      rw [hs] at hrun
      rw [extend_bool_step order label next extra program large h a c hs]
      exact ih c hrun

end Qatlib.Papers.AdiabEquiv04.MainResults
