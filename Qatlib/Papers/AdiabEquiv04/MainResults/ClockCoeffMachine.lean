/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Computability.TuringMachine.Computable
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCoeffAlphabet

@[expose] public section

/-!
# A finite transducer for explicit local matrix entries

For a fixed finite gate table, [AharonovEtAl2007Adiabatic], Theorem
3.1 admits an entrywise coefficient alphabet. The machine below
expands a list of stencil and gate records to its complete entry list.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults

namespace CoeffMachine

/-- Input, temporary reversed coefficients, and output. -/
inductive Tape where
  | input
  | reversed
  | output
  deriving DecidableEq

/-- The transducer uses exactly three tapes. -/
instance : Fintype Tape where
  elems := {.input, .reversed, .output}
  complete a := by cases a <;> simp

/-- Every tape has one common finite alphabet with record and coefficient tags. -/
abbrev Symbol (g : ℕ) := ClockLocalRecord (Fin g) ⊕ ClockCoefficient (Fin g)

/-- Encode an input stream in the record part of the alphabet. -/
def inWord {g : ℕ} (rs : List (ClockLocalRecord (Fin g))) : List (Symbol g) :=
  rs.map Sum.inl

/-- Encode an output stream in the coefficient part of the alphabet. -/
def outWord {g : ℕ} (cs : List (ClockCoefficient (Fin g))) : List (Symbol g) :=
  cs.map Sum.inr

/-- The machine either consumes a record or restores output order. -/
abbrev Program (g : ℕ) := TM2.Stmt (fun _ : Tape => Symbol g) Bool (Option (Symbol g))

/-- The fixed finite set of stencil and gate records. -/
def records (g : ℕ) : List (ClockLocalRecord (Fin g)) :=
  .clockInit :: .input :: .clockPenalty ::
    (List.finRange g).flatMap fun tag => [.first tag, .interior tag, .last tag]

/-- Every input record has a finite dispatch branch. -/
theorem mem_records {g : ℕ} (r : ClockLocalRecord (Fin g)) : r ∈ records g := by
  cases r with
  | clockInit => simp [records]
  | input => simp [records]
  | clockPenalty => simp [records]
  | first tag =>
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨tag, List.mem_finRange tag, by simp⟩
  | interior tag =>
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨tag, List.mem_finRange tag, by simp⟩
  | last tag =>
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨tag, List.mem_finRange tag, by simp⟩

/-- One finite transition pushes all cells for the currently read stencil. -/
def pushCells {g : ℕ} : List (Symbol g) → Program g
  | [] => load (fun _ => none) (goto fun _ => false)
  | c :: cs => push Tape.reversed (fun _ => c) (pushCells cs)

/-- Dispatch once on the fixed finite record alphabet. -/
def dispatch {g : ℕ} : List (ClockLocalRecord (Fin g)) → Program g
  | [] => load (fun _ => none) (goto fun _ => true)
  | r :: rs => branch (fun m => m == some (.inl r)) (pushCells (outWord r.entries)) (dispatch rs)

/-- Output coefficients in the exact row and column order. -/
def program (g : ℕ) : Bool → Program g
  | false => pop Tape.input (fun _ r => r) (dispatch (records g))
  | true =>
    pop Tape.reversed (fun _ c => c) <|
      branch Option.isNone halt <|
        push Tape.output (fun m => m.getD (.inr .zero)) (load (fun _ => none) (goto fun _ => true))

/-- The fixed-gate-table coefficient transducer. -/
abbrev machine (g : ℕ) : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ _ := Symbol g
  Λ := Bool
  main := false
  σ := Option (Symbol g)
  initialState := none
  m := program g

/-- Display the three tapes in the chosen stack arrangement. -/
def contents {g : ℕ} (input rev out : List (Symbol g)) : Tape → List (Symbol g)
  | .input => input
  | .reversed => rev
  | .output => out

/-- The boundary state of a complete coefficient transition. -/
def cfg {g : ℕ} (label : Option Bool) (input rev out : List (Symbol g)) : (machine g).Cfg :=
  ⟨label, none, contents input rev out⟩

/-- Count exact native transitions. -/
def At {g : ℕ} (steps : ℕ) (a b : (machine g).Cfg) : Prop :=
  (flip bind (machine g).step)^[steps] (some a) = some b

/-- A single native transition in the exact count relation. -/
theorem At.one {g : ℕ} {a b : (machine g).Cfg} (h : (machine g).step a = some b) : At 1 a b := h

/-- Consecutive native executions concatenate their lengths. -/
theorem At.append {g m n : ℕ} {a b c : (machine g).Cfg} (h : At m a b) (k : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, k]

/-- The input stack can be updated without changing the coefficient stacks. -/
private theorem upd_in {g : ℕ} (s t r o : List (Symbol g)) :
    Function.update (contents s r o) Tape.input t = contents t r o := by
  funext a
  cases a <;> rfl

/-- Update the temporary coefficient stack without changing the other tapes. -/
private theorem upd_rev {g : ℕ} (s r o t : List (Symbol g)) :
    Function.update (contents s r o) Tape.reversed t = contents s t o := by
  funext a
  cases a <;> rfl

/-- Update the output coefficient stack without changing the other tapes. -/
private theorem upd_out {g : ℕ} (s r o t : List (Symbol g)) :
    Function.update (contents s r o) Tape.output t = contents s r t := by
  funext a
  cases a <;> rfl

/-- The record's finite cell instruction appends its reversed coefficients. -/
private theorem push_eval {g : ℕ} (cs : List (Symbol g)) (m : Option (Symbol g))
    (s r o : List (Symbol g)) :
    TM2.stepAux (pushCells cs) m (contents s r o) = cfg (some false) s (cs.reverse ++ r) o := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    simp only [pushCells, TM2.stepAux, contents.eq_2, upd_rev, ih, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    rfl

/-- If a record occurs in the finite dispatch table, it writes all its coefficients. -/
private theorem dispatch_hit {g : ℕ} (rs : List (ClockLocalRecord (Fin g)))
    (record : ClockLocalRecord (Fin g)) (hr : record ∈ rs) (s r o : List (Symbol g)) :
    TM2.stepAux (dispatch rs) (some (.inl record)) (contents s r o) =
      cfg (some false) s ((outWord record.entries).reverse ++ r) o := by
  induction rs with
  | nil => simp at hr
  | cons entry rs ih =>
    by_cases h : record = entry
    · subst entry
      simp only [dispatch, TM2.stepAux, beq_self_eq_true, push_eval]
      rfl
    · have hm : record ∈ rs := (List.mem_cons.mp hr).resolve_left h
      have htest : ((some (.inl record) : Option (Symbol g)) == some (.inl entry)) = false := by
        simp [h]
      simp only [dispatch, TM2.stepAux, htest, Bool.cond_false]
      exact ih hm

/-- The empty-read branch moves from collection to the output pass. -/
private theorem dispatch_empty {g : ℕ} (rs : List (ClockLocalRecord (Fin g)))
    (r o : List (Symbol g)) :
    TM2.stepAux (dispatch rs) none (contents [] r o) = cfg (some true) [] r o := by
  induction rs with
  | nil => rfl
  | cons entry rs ih =>
    change TM2.stepAux (dispatch rs) none (contents [] r o) = _
    exact ih

/-- Read all records, followed by one transition on the empty input. -/
private theorem collect {g : ℕ} (rs : List (ClockLocalRecord (Fin g)))
    (r o : List (Symbol g)) :
    At (rs.length + 1) (cfg (some false) (inWord rs) r o)
      (cfg (some true) [] ((outWord (ClockLocalRecord.emit rs)).reverse ++ r) o) := by
  induction rs generalizing r with
  | nil =>
    apply At.one
    simp only [FinTM2.step, TM2.step, cfg, program, inWord, List.map_nil,
      TM2.stepAux, contents.eq_1, List.head?_nil, List.tail_nil, upd_in]
    rw [dispatch_empty]
    rfl
  | cons entry rs ih =>
    have h : At 1 (cfg (some false) (inWord (entry :: rs)) r o)
        (cfg (some false) (inWord rs) ((outWord entry.entries).reverse ++ r) o) := by
      apply At.one
      simp only [FinTM2.step, TM2.step, cfg, program, inWord, List.map_cons,
        TM2.stepAux, contents.eq_1, List.head?_cons, List.tail_cons, upd_in]
      rw [dispatch_hit (records g) entry (mem_records entry)]
      rfl
    simpa only [ClockLocalRecord.emit, outWord, List.flatMap_cons, List.map_append,
      List.reverse_append, List.append_assoc, List.length_cons, Nat.add_comm 1 (rs.length + 1)]
      using h.append (ih ((outWord entry.entries).reverse ++ r))

/-- Restore the output order in one transition per symbol and one empty-read transition. -/
private theorem restore {g : ℕ} (r o : List (Symbol g)) :
    At (r.length + 1) (cfg (some true) [] r o) (cfg none [] [] (r.reverse ++ o)) := by
  induction r generalizing o with
  | nil =>
    apply At.one
    simp only [FinTM2.step, TM2.step, cfg, program, TM2.stepAux, contents.eq_2,
      List.head?_nil, List.tail_nil, upd_rev, List.reverse_nil, List.nil_append]
    rfl
  | cons c cs ih =>
    have h : At 1 (cfg (some true) [] (c :: cs) o) (cfg (some true) [] cs (c :: o)) := by
      apply At.one
      simp only [FinTM2.step, TM2.step, cfg, program, TM2.stepAux, contents.eq_2,
        List.head?_cons, List.tail_cons, upd_rev, contents.eq_3, upd_out]
      rfl
    simpa only [List.length_cons, Nat.add_comm 1 (cs.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (c :: o))

/-- The initial bundled configuration puts the records on the input tape. -/
private theorem init_cfg {g : ℕ} (rs : List (Symbol g)) :
    initList (machine g) rs = cfg (some false) rs [] [] := by
  unfold initList cfg
  congr 1
  funext a
  cases a <;> rfl

/-- The final bundled configuration puts the coefficients on the output tape. -/
private theorem halt_cfg {g : ℕ} (cs : List (Symbol g)) :
    haltList (machine g) cs = cfg none [] [] cs := by
  unfold haltList cfg
  congr 1
  funext a
  cases a <;> rfl

/-- A fixed finite machine emits exactly the explicit local coefficient
list from the tagged input records. -/
theorem runs {g : ℕ} (rs : List (ClockLocalRecord (Fin g))) :
    At ((rs.length + 1) + ((ClockLocalRecord.emit rs).length + 1))
      (initList (machine g) (inWord rs)) (haltList (machine g) (outWord (ClockLocalRecord.emit rs))) := by
  rw [init_cfg, halt_cfg]
  have h₁ := collect rs [] []
  have h₂ := restore (outWord (ClockLocalRecord.emit rs)).reverse []
  rw [List.append_nil] at h₁
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  simp only [outWord, List.length_map] at h₂
  exact h₁.append h₂

/-- Coefficient emission is linear in the number of supplied tagged
records in the native model, with at most 1024 output symbols per record. -/
noncomputable def emitPoly (g : ℕ) :
    TM2ComputableInPolyTime (inWord (g := g)) (outWord (g := g)) ClockLocalRecord.emit where
  tm := machine g
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 1025 * Polynomial.X + Polynomial.C 2
  outputsFun rs := {
    steps := (rs.length + 1) + ((ClockLocalRecord.emit rs).length + 1)
    evals_in_steps := by
      change (flip bind (machine g).step)^[((rs.length + 1) + ((ClockLocalRecord.emit rs).length + 1))]
        (some (initList (machine g) (List.map id (inWord rs)))) =
        some (haltList (machine g) (List.map id (outWord (ClockLocalRecord.emit rs))))
      rw [List.map_id, List.map_id]
      exact runs rs
    steps_le_m := by
      have h := ClockLocalRecord.emit_length_le rs
      simp only [inWord, List.length_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  }

end CoeffMachine

end Qatlib.Papers.AdiabEquiv04.MainResults
