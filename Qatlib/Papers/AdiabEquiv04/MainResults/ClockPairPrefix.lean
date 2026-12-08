/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPrefixTransfer

@[expose] public section

/-!
# Extract the first two framed wire keys

Read two keys with one marker per bit and a terminator per key. The
copied prefix preserves its reading order and stops at the next gate.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockPairPrefix

/-- The optional pair records whether another key follows and whether to read a data bit. -/
abbrev Label := Option (Bool × Bool)

/-- Read a marker or a data bit, or restore the buffered key pair to the output. -/
def program {A : Type} (fallback : A) (mark : A → Bool) :
    Label → TM2.Stmt (fun _ : Fin 3 => A) Label (Option A)
  | none =>
    pop 1 (fun _ x => x) <| branch Option.isNone halt <|
      push 2 (fun x => x.getD fallback) (load (fun _ => none) (goto fun _ => none))
  | some (more, data) =>
    pop 0 (fun _ x => x) <| push 1 (fun x => x.getD fallback) <|
      if data then load (fun _ => none) (goto fun _ => some (more, false))
      else branch (fun x => x.any mark)
        (load (fun _ => none) (goto fun _ => some (more, true)))
        (load (fun _ => none) (goto fun _ => if more then some (false, false) else none))

/-- The source, buffer and output stacks in position order. -/
def cfg {A : Type} (l : Option Label) (source reverse dest : List A) :
    TM2.Cfg (fun _ : Fin 3 => A) Label (Option A) :=
  ⟨l, none, ClockPrefix.tapes source reverse dest⟩

/-- Native executions of the first-wire-pair reader. -/
def At {A : Type} (fallback : A) (mark : A → Bool) (steps : ℕ)
    (a b : TM2.Cfg (fun _ : Fin 3 => A) Label (Option A)) : Prop :=
  (flip bind (TM2.step (program fallback mark)))^[steps] (some a) = some b

/-- One native transition is an execution of length one. -/
theorem At.one {A : Type} {fallback : A} {mark : A → Bool}
    {a b : TM2.Cfg (fun _ : Fin 3 => A) Label (Option A)}
    (h : TM2.step (program fallback mark) a = some b) : At fallback mark 1 a b := h

/-- Consecutive executions of the reader add their counts. -/
theorem At.append {A : Type} {fallback : A} {mark : A → Bool} {m n : ℕ}
    {a b c : TM2.Cfg (fun _ : Fin 3 => A) Label (Option A)}
    (h : At fallback mark m a b) (k : At fallback mark n b c) : At fallback mark (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- Encode each data bit using a true marker and end the key with a false marker. -/
def key {A : Type} (enc : Bool → A) : List Bool → List A
  | [] => [enc false]
  | b :: bs => enc true :: enc b :: key enc bs

/-- The first position is the source stack. -/
private theorem update_src {A : Type} (s r d v : List A) :
    Function.update (ClockPrefix.tapes s r d) 0 v = ClockPrefix.tapes v r d := by
  funext i
  fin_cases i <;> rfl

/-- The second position is the reverse stack. -/
private theorem update_rev {A : Type} (s r d v : List A) :
    Function.update (ClockPrefix.tapes s r d) 1 v = ClockPrefix.tapes s v d := by
  funext i
  fin_cases i <;> rfl

/-- The third position is the destination stack. -/
private theorem update_dst {A : Type} (s r d v : List A) :
    Function.update (ClockPrefix.tapes s r d) 2 v = ClockPrefix.tapes s r v := by
  funext i
  fin_cases i <;> rfl

/-- Reading the source tape returns the source word. -/
private theorem read_src {A : Type} (s r d : List A) : ClockPrefix.tapes s r d 0 = s := rfl

/-- Reading the buffer tape returns the buffered word. -/
private theorem read_rev {A : Type} (s r d : List A) : ClockPrefix.tapes s r d 1 = r := rfl

/-- Reading the destination tape returns the output so far. -/
private theorem read_dst {A : Type} (s r d : List A) : ClockPrefix.tapes s r d 2 = d := rfl

/-- Reading one key consumes exactly its encoded prefix and buffers it in reverse order. -/
private theorem collect {A : Type} (fallback : A) (mark : A → Bool) (enc : Bool → A)
    (hmark : ∀ b, mark (enc b) = b) (more : Bool) (bits : List Bool) (s r d : List A) :
    At fallback mark (key enc bits).length
      (cfg (some (some (more, false))) (key enc bits ++ s) r d)
      (cfg (some (if more then some (false, false) else none)) s ((key enc bits).reverse ++ r) d) := by
  induction bits generalizing r with
  | nil =>
    apply At.one
    simp [key, cfg, program, read_src, update_src, read_rev, update_rev, hmark]
  | cons b bs ih =>
    let suffix := key enc bs ++ s
    have h₁ : At fallback mark 1
        (cfg (some (some (more, false))) (enc true :: enc b :: suffix) r d)
        (cfg (some (some (more, true))) (enc b :: suffix) (enc true :: r) d) := by
      apply At.one
      simp [cfg, program, read_src, update_src, read_rev, update_rev, hmark]
    have h₂ : At fallback mark 1
        (cfg (some (some (more, true))) (enc b :: suffix) (enc true :: r) d)
        (cfg (some (some (more, false))) suffix (enc b :: enc true :: r) d) := by
      apply At.one
      simp [cfg, program, read_src, update_src, read_rev, update_rev]
    have h := h₁.append (h₂.append (ih (enc b :: enc true :: r)))
    have hn : 1 + (1 + (key enc bs).length) = (key enc (b :: bs)).length := by
      simp only [key, List.length_cons]
      omega
    rw [hn] at h
    simpa only [suffix, key, List.cons_append, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.nil_append] using h

/-- Restore the buffered pair on the destination stack in its original order. -/
private theorem restore {A : Type} (fallback : A) (mark : A → Bool) (s r d : List A) :
    At fallback mark (r.length + 1) (cfg (some none) s r d) (cfg none s [] (r.reverse ++ d)) := by
  induction r generalizing d with
  | nil =>
    apply At.one
    simp [cfg, program, read_rev, update_rev]
  | cons x xs ih =>
    have h : At fallback mark 1 (cfg (some none) s (x :: xs) d)
        (cfg (some none) s xs (x :: d)) := by
      apply At.one
      simp [cfg, program, read_rev, update_rev, read_dst, update_dst]
    simpa only [List.length_cons, Nat.add_comm 1 (xs.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (x :: d))

/-- The seed for identity padding is recovered from the actual encoded first pair. -/
theorem runs {A : Type} (fallback : A) (mark : A → Bool) (enc : Bool → A)
    (hmark : ∀ b, mark (enc b) = b) (first second : List Bool) (s d : List A) :
    let pair := key enc first ++ key enc second
    At fallback mark (2 * pair.length + 1) (cfg (some (some (true, false))) (pair ++ s) [] d)
      (cfg none s [] (pair ++ d)) := by
  intro pair
  have h₁ := collect fallback mark enc hmark true first (key enc second ++ s) [] d
  have h₂ := collect fallback mark enc hmark false second s (key enc first).reverse d
  rw [List.append_nil] at h₁
  have h := h₁.append h₂
  have he : (key enc second).reverse ++ (key enc first).reverse = pair.reverse := by
    simp [pair]
  rw [he] at h
  have h' := h.append (restore fallback mark s pair.reverse d)
  have hn : (key enc first).length + (key enc second).length + (pair.reverse.length + 1) =
      2 * pair.length + 1 := by simp only [List.length_reverse]; simp only [pair, List.length_append]; omega
  rw [hn, List.reverse_reverse] at h'
  simpa only [pair, List.append_assoc] using h'

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockPairPrefix
