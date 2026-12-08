/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

/-!
# Compose native clock compiler stages with different alphabets

A stage can use the part of a shared finite alphabet identified by
a retraction. Its native executions preserve both the stack embedding
and the number of transitions, with its halt replaced by a continuation.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockTape

/-- Translate stack operations to the shared alphabet and larger tape set. -/
def statement {A B K J L M V : Type} (encode : A → B) (decode : B → A)
    (tape : K → J) (label : L → M) (next : M) :
    TM2.Stmt (fun _ : K => A) L V → TM2.Stmt (fun _ : J => B) M V
  | .push k f q => .push (tape k) (encode ∘ f) (statement encode decode tape label next q)
  | .peek k f q => .peek (tape k) (fun v a => f v (a.map decode))
      (statement encode decode tape label next q)
  | .pop k f q => .pop (tape k) (fun v a => f v (a.map decode))
      (statement encode decode tape label next q)
  | .load f q => .load f (statement encode decode tape label next q)
  | .branch f l r => .branch f (statement encode decode tape label next l)
      (statement encode decode tape label next r)
  | .goto f => .goto (label ∘ f)
  | .halt => .goto (fun _ => next)

/-- Place the encoded stage tapes amongst the untouched spectator tapes. -/
def tapes {A B K J E : Type} (encode : A → B) (order : J ≃ K ⊕ E)
    (stage : K → List A) (extra : E → List B) : J → List B :=
  fun j => (order j).elim (fun k => (stage k).map encode) extra

/-- Writing an encoded stack updates exactly the corresponding stage tape. -/
private theorem update_tape {A B K J E : Type} [DecidableEq K] [DecidableEq J]
    (encode : A → B) (order : J ≃ K ⊕ E) (S : K → List A) (extra : E → List B)
    (k : K) (vs : List A) :
    Function.update (tapes encode order S extra) (order.symm (.inl k)) (vs.map encode) =
      tapes encode order (Function.update S k vs) extra := by
  funext j
  by_cases hj : j = order.symm (.inl k)
  · subst j
    simp [tapes]
  · rw [Function.update_of_ne hj]
    cases h : order j with
    | inr e => simp [tapes, h]
    | inl a =>
      have ha : a ≠ k := by
        intro e
        apply hj
        apply order.injective
        simp [h, e]
      simp [tapes, h, Function.update_of_ne ha]

/-- Encode all stage stacks and interpret its halt as the chosen continuation. -/
def configuration {A B K J E L M V : Type} (encode : A → B)
    (order : J ≃ K ⊕ E) (label : L → M) (next : M) (extra : E → List B)
    (c : TM2.Cfg (fun _ : K => A) L V) : TM2.Cfg (fun _ : J => B) M V :=
  ⟨some (c.l.elim next label), c.var, tapes encode order c.stk extra⟩

/-- Every primitive statement preserves the alphabet and tape embedding. -/
private theorem step_aux {A B K J E L M V : Type} [DecidableEq K] [DecidableEq J]
    (encode : A → B) (decode : B → A) (hdecode : Function.LeftInverse decode encode)
    (order : J ≃ K ⊕ E) (label : L → M) (next : M) (extra : E → List B)
    (q : TM2.Stmt (fun _ : K => A) L V) (v : V) (S : K → List A) :
    TM2.stepAux (statement encode decode (fun k => order.symm (.inl k)) label next q) v
      (tapes encode order S extra) =
      configuration encode order label next extra (TM2.stepAux q v S) := by
  have hhead (xs : List A) : (xs.map encode).head?.map decode = xs.head? := by
    cases xs with
    | nil => rfl
    | cons a as => simp [hdecode a]
  have htail (xs : List A) : (xs.map encode).tail = xs.tail.map encode := by
    cases xs <;> rfl
  have ht (S : K → List A) (k : K) :
      tapes encode order S extra (order.symm (.inl k)) = (S k).map encode := by
    simp [tapes]
  induction q generalizing v S with
  | push k f rest ih =>
    simp only [statement, TM2.stepAux, ht, Function.comp_apply,
      ← List.map_cons, update_tape, ih]
  | peek k f rest ih =>
    simp only [statement, TM2.stepAux, ht, hhead, ih]
  | pop k f rest ih =>
    simp only [statement, TM2.stepAux, ht, hhead, htail, update_tape, ih]
  | load f rest ih => simp only [statement, TM2.stepAux, ih]
  | branch f yes no ihYes ihNo =>
    cases h : f v <;> simp only [statement, TM2.stepAux, h, Bool.cond_true, Bool.cond_false, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

/-- One transition of the original stage gives one transition in the shared machine. -/
theorem step {A B K J E L M V : Type} [DecidableEq K] [DecidableEq J]
    (encode : A → B) (decode : B → A) (hdecode : Function.LeftInverse decode encode)
    (order : J ≃ K ⊕ E) (label : L → M) (next : M) (extra : E → List B)
    (program : L → TM2.Stmt (fun _ : K => A) L V)
    (combined : M → TM2.Stmt (fun _ : J => B) M V)
    (h : ∀ l, combined (label l) =
      statement encode decode (fun k => order.symm (.inl k)) label next (program l))
    (a b : TM2.Cfg (fun _ : K => A) L V) (hstep : TM2.step program a = some b) :
    TM2.step combined (configuration encode order label next extra a) =
      some (configuration encode order label next extra b) := by
  obtain ⟨la, v, S⟩ := a
  cases la with
  | none => simp at hstep
  | some l =>
    change some (TM2.stepAux (program l) v S) = some b at hstep
    obtain rfl := Option.some.inj hstep
    change some (TM2.stepAux (combined (label l)) v (tapes encode order S extra)) = _
    rw [h l, step_aux encode decode hdecode]

/-- The alphabet and tape embedding preserves an entire exact execution. -/
theorem run {A B K J E L M V : Type} [DecidableEq K] [DecidableEq J]
    (encode : A → B) (decode : B → A) (hdecode : Function.LeftInverse decode encode)
    (order : J ≃ K ⊕ E) (label : L → M) (next : M) (extra : E → List B)
    (program : L → TM2.Stmt (fun _ : K => A) L V)
    (combined : M → TM2.Stmt (fun _ : J => B) M V)
    (h : ∀ l, combined (label l) =
      statement encode decode (fun k => order.symm (.inl k)) label next (program l))
    (steps : ℕ) (a b : TM2.Cfg (fun _ : K => A) L V)
    (hrun : (flip bind (TM2.step program))^[steps] (some a) = some b) :
    (flip bind (TM2.step combined))^[steps] (some (configuration encode order label next extra a)) =
      some (configuration encode order label next extra b) := by
  have hnone (k : ℕ) : (flip bind (TM2.step program))^[k] none = none := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, show flip bind (TM2.step program) none = none from rfl, ih]
  induction steps generalizing a with
  | zero =>
    obtain rfl := Option.some.inj hrun
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hrun ⊢
    change (flip bind (TM2.step program))^[k] (TM2.step program a) = some b at hrun
    change (flip bind (TM2.step combined))^[k] (TM2.step combined
      (configuration encode order label next extra a)) = _
    cases hs : TM2.step program a with
    | none =>
      rw [hs, hnone] at hrun
      simp at hrun
    | some mid =>
      rw [hs] at hrun
      rw [step encode decode hdecode order label next extra program combined h a mid hs]
      exact ih mid hrun

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockTape
