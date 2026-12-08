/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockTapeCopy
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockTapeEmbedding

@[expose] public section

/-!
# A native TM2 loop for repeating a finite tape word

One symbol of the counter starts one complete execution of the two-pass
copier. The counter is consumed, the source is preserved, and the
accumulator receives the repeated source word in its original order.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockRepeat

/-- Source, scratch and destination are the copier's tapes. The fourth tape counts repetitions. -/
abbrev Tape := Fin 3 ⊕ Unit

/-- An empty counter halts. Every nonempty counter tick enters the copier. -/
def program {A : Type} (fallback : A) :
    Option Bool → TM2.Stmt (fun _ : Tape => A) (Option Bool) (Option A)
  | none =>
    pop (.inr ()) (fun _ token => token) <|
      branch Option.isNone halt (load (fun _ => none) (goto fun _ => some false))
  | some phase => ClockTape.statement id id Sum.inl some none (ClockCopy.program fallback phase)

/-- The copier's stacks, with the counter on its own tape. -/
def tapes {A : Type} (count source reverse dest : List A) : Tape → List A :=
  ClockTape.tapes id (Equiv.refl Tape) (ClockCopy.tapes source reverse dest) (fun _ => count)

/-- Each outer step and copier stage starts with empty symbol memory. -/
def cfg {A : Type} (label : Option (Option Bool)) (count source reverse dest : List A) :
    TM2.Cfg (fun _ : Tape => A) (Option Bool) (Option A) :=
  ⟨label, none, tapes count source reverse dest⟩

/-- Exact transition count for the repeat machine. -/
def At {A : Type} (fallback : A) (steps : ℕ)
    (a b : TM2.Cfg (fun _ : Tape => A) (Option Bool) (Option A)) : Prop :=
  (flip bind (TM2.step (program fallback)))^[steps] (some a) = some b

/-- Successive repeat-machine executions add their transition counts. -/
theorem At.append {A : Type} {fallback : A} {m n : ℕ}
    {a b c : TM2.Cfg (fun _ : Tape => A) (Option Bool) (Option A)}
    (h : At fallback m a b) (k : At fallback n b c) : At fallback (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- Rewriting the counter leaves the three copier tapes unchanged. -/
private theorem update_count {A : Type} (count source reverse dest next : List A) :
    Function.update (tapes count source reverse dest) (.inr ()) next =
      tapes next source reverse dest := by
  funext i
  cases i with
  | inl p =>
    have hp : (Sum.inl p : Tape) ≠ Sum.inr () := by simp
    rw [Function.update_of_ne hp]
    rfl
  | inr p => cases p; simp [tapes, ClockTape.tapes]

/-- One full copier pass returns to the loop's head with the new destination word. -/
private theorem copy_phase {A : Type} (fallback : A) (count source dest : List A) :
    At fallback (2 * source.length + 2)
      (cfg (some (some false)) count source [] dest)
      (cfg (some none) count source [] (source ++ dest)) :=
  ClockTape.run id id (fun _ => rfl) (Equiv.refl Tape) some none (fun _ => count)
    (ClockCopy.program fallback) (program fallback) (fun _ => rfl)
    _ _ _ (ClockCopy.runs fallback source dest)

/-- Consume one counter symbol and start the copier. -/
private theorem tick {A : Type} (fallback token : A) (count source dest : List A) :
    At fallback 1 (cfg (some none) (token :: count) source [] dest)
      (cfg (some (some false)) count source [] dest) := by
  change TM2.step (program fallback) (cfg (some none) (token :: count) source [] dest) =
    some (cfg (some (some false)) count source [] dest)
  simp only [TM2.step, cfg, program, TM2.stepAux]
  rw [show tapes (token :: count) source [] dest (.inr ()) = token :: count from rfl]
  simp only [List.head?_cons, List.tail_cons, Option.isNone_some, Bool.cond_false,
    update_count]

/-- Reading the empty counter halts after one transition. -/
private theorem stop {A : Type} (fallback : A) (source dest : List A) :
    At fallback 1 (cfg (some none) [] source [] dest) (cfg none [] source [] dest) := by
  change TM2.step (program fallback) (cfg (some none) [] source [] dest) =
    some (cfg none [] source [] dest)
  simp only [TM2.step, cfg, program, TM2.stepAux]
  rw [show tapes [] source [] dest (.inr ()) = [] from rfl]
  simp only [List.head?_nil, List.tail_nil, Option.isNone_none, Bool.cond_true,
    update_count]

/-- Repeat the source once per counter symbol, with an exact native cost. -/
theorem runs {A : Type} (fallback : A) (count source dest : List A) :
    At fallback (count.length * (2 * source.length + 3) + 1)
      (cfg (some none) count source [] dest)
      (cfg none [] source [] ((List.replicate count.length source).flatten ++ dest)) := by
  induction count generalizing dest with
  | nil => simpa using stop fallback source dest
  | cons token count ih =>
    have h := (tick fallback token count source dest).append
      ((copy_phase fallback count source dest).append (ih (source ++ dest)))
    have hsteps : 1 + ((2 * source.length + 2) + (count.length * (2 * source.length + 3) + 1)) =
        (token :: count).length * (2 * source.length + 3) + 1 := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    rw [hsteps] at h
    rw [List.length_cons, List.replicate_succ', List.flatten_append]
    simpa only [List.length_cons, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc] using h

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockRepeat
