/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Machines.QtmMachines.ReversibleOps.ConfigurationStep
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Clean simulation by recording and reversing local transitions

Each simulated transition saves the overwritten symbol and old control state in one history
cell. Its inverse recovers the old head from the saved pair and the rule. Between computation
and reversal, an exclusive-or copy into a separate classical output register preserves the
computed output. This is the compute–copy–uncompute construction at the level of
configurations with separate work, history, and output storage.

The model charges one tick per work transition with its history operation and one tick per
copied bit. Peak space counts nonblank work cells, occupied history cells, and reserved output
bits at the configurations of the execution. The output selector supplies the classical bits
read by the copy operation. A compilation to a synchronized single-tape
machine would also need to account for head travel and phase control.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.QtmMachines.ReversibleOps

variable {Q A : Type*} [Zero A] {width : ℕ}

/-- A work configuration with a stack of saved state-symbol pairs and a classical output bank. -/
structure HistoryConfiguration (Q A : Type*) [Zero A] (width : ℕ) where
  /-- The work configuration of the simulated machine. -/
  work : Configuration Q A
  /-- Saved inputs to the most recent transitions, newest first. -/
  history : List (Q × A)
  /-- The fixed-width output bank. -/
  output : Fin width → Bool

/-- Record the overwritten symbol and state, then advance the work configuration. -/
noncomputable def pushHistory (M : Machine Q A) (c : HistoryConfiguration Q A width) :
    HistoryConfiguration Q A width :=
  ⟨step M c.work, (c.work.state, c.work.tape c.work.head) :: c.history, c.output⟩

/-- Reconstruct the previous head and overwrite it with the saved symbol. -/
noncomputable def restoreWork (M : Machine Q A) (entry : Q × A) (c : Configuration Q A) :
    Configuration Q A :=
  let i := c.head - (M entry.1 entry.2).move.offset
  ⟨entry.1, c.tape.update i entry.2, i⟩

/-- Restoring a saved local input after a step recovers the whole work configuration. -/
@[simp] theorem restoreWork_step (M : Machine Q A) (c : Configuration Q A) :
    restoreWork M (c.state, c.tape c.head) (step M c) = c := by
  cases c
  simp [restoreWork, step]

/-- The saved pair matches the current state and the symbol at the recovered old head. -/
def HistoryEntryMatches (M : Machine Q A) (entry : Q × A) (c : Configuration Q A) : Prop :=
  let u := M entry.1 entry.2
  u.state = c.state ∧ u.write = c.tape (c.head - u.move.offset)

/-- The local check is equivalent to reconstructing a genuine predecessor. -/
theorem step_restoreWork_eq_iff (M : Machine Q A) (entry : Q × A) (c : Configuration Q A) :
    step M (restoreWork M entry c) = c ↔ HistoryEntryMatches M entry c := by
  obtain ⟨q, a⟩ := entry
  let i := c.head - (M q a).move.offset
  have hstep : step M (restoreWork M (q, a) c) =
      ⟨(M q a).state, c.tape.update i (M q a).write, c.head⟩ := by
    have hread : c.tape.update i a i = a := by simp [Finsupp.update_apply]
    change step M ⟨q, c.tape.update i a, i⟩ = _
    simp [step, hread, i]
  rw [hstep]
  constructor
  · intro h
    refine ⟨congrArg Configuration.state h, ?_⟩
    simpa [Finsupp.update_apply] using congrArg (fun c : Configuration Q A => c.tape i) h
  · rintro ⟨hs, hw⟩
    exact Configuration.ext hs (by rw [hw, Finsupp.update_self]) rfl

/-- Pop one history cell after checking its state and symbol against the current configuration. -/
noncomputable def popHistory (M : Machine Q A) (c : HistoryConfiguration Q A width) :
    Option (HistoryConfiguration Q A width) := by
  classical
  exact match c.history with
  | [] => none
  | entry :: rest =>
    let work := restoreWork M entry c.work
    if HistoryEntryMatches M entry c.work then some ⟨work, rest, c.output⟩ else none

/-- The most recently logged work transition can always be reversed. -/
@[simp] theorem popHistory_pushHistory (M : Machine Q A) (c : HistoryConfiguration Q A width) :
    popHistory M (pushHistory M c) = some c := by
  cases c
  simp [popHistory, pushHistory, ← step_restoreWork_eq_iff]

/-- The reverse operation is defined precisely on the image of the forward operation. -/
theorem popHistory_eq_some_iff (M : Machine Q A) (a b : HistoryConfiguration Q A width) :
    popHistory M b = some a ↔ pushHistory M a = b := by
  constructor
  · intro h
    obtain ⟨work, hist, output⟩ := b
    cases hist with
    | nil => simp [popHistory] at h
    | cons entry rest =>
      classical
      change (if HistoryEntryMatches M entry work then
        some ⟨restoreWork M entry work, rest, output⟩ else none) = some a at h
      split at h
      next he =>
        have ha := Option.some.inj h
        subst a
        have hstep := (step_restoreWork_eq_iff M entry work).mpr he
        unfold pushHistory
        rw [hstep]
        cases entry
        simp [restoreWork, Finsupp.update_apply]
      next => simp at h
  · rintro rfl
    exact popHistory_pushHistory M a

/-- Copy the classical bits selected by `readOutput` by exclusive-or into the output bank. -/
def copyOutput (readOutput : Configuration Q A → Fin width → Bool)
    (c : HistoryConfiguration Q A width) : HistoryConfiguration Q A width :=
  { c with output := fun i => if readOutput c.work i then !(c.output i) else c.output i }

/-- Copying twice clears exactly the bits changed by the first copy. -/
theorem copyOutput_involutive (readOutput : Configuration Q A → Fin width → Bool) :
    Function.Involutive (copyOutput readOutput) := by
  rintro ⟨work, hist, output⟩
  have he : (fun i => if readOutput work i then
      !(if readOutput work i then !(output i) else output i)
      else if readOutput work i then !(output i) else output i) = output := by
    funext i
    cases readOutput work i <;> simp
  simp [copyOutput, he]

/-- The charged operations of the simulator. -/
inductive HistoryOperation where
  | compute
  | copy
  | uncompute

/-- Copying costs one tick per bit; each other operation costs one work-and-history tick. -/
def HistoryOperation.ticks (width : ℕ) : HistoryOperation → ℕ
  | .compute => 1
  | .copy => width
  | .uncompute => 1

/-- Space in units of one nonblank work cell, history record, or reserved output bit. -/
def HistoryConfiguration.liveCells (c : HistoryConfiguration Q A width) : ℕ :=
  c.work.tape.support.card + c.history.length + width

/-- Apply one operation, with reversal partial only on configurations outside its domain. -/
noncomputable def applyOperation (M : Machine Q A) (readOutput : Configuration Q A → Fin width → Bool)
    (op : HistoryOperation) (c : HistoryConfiguration Q A width) :
    Option (HistoryConfiguration Q A width) :=
  match op with
  | .compute => some (pushHistory M c)
  | .copy => some (copyOutput readOutput c)
  | .uncompute => popHistory M c

/-- The final configuration and exact tick count and peak occupancy of one execution. -/
structure HistoryExecution (Q A : Type*) [Zero A] (width : ℕ) where
  /-- The configuration after all operations. -/
  final : HistoryConfiguration Q A width
  /-- Total charged ticks. -/
  ticks : ℕ
  /-- Maximum live cells over all configurations, including both endpoints. -/
  peak : ℕ

/-- Run the operations and read both resources from the same configuration sequence. -/
noncomputable def executeHistory (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) :
    List HistoryOperation → HistoryConfiguration Q A width → Option (HistoryExecution Q A width)
  | [], c => some ⟨c, 0, c.liveCells⟩
  | op :: rest, c => do
    let next ← applyOperation M readOutput op c
    let suffix ← executeHistory M readOutput rest next
    pure ⟨suffix.final, op.ticks width + suffix.ticks, max c.liveCells suffix.peak⟩

/-- The initial configuration is included in the peak space measurement. -/
theorem initial_liveCells_le_peak (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (program : List HistoryOperation)
    (c : HistoryConfiguration Q A width) (r : HistoryExecution Q A width)
    (h : executeHistory M readOutput program c = some r) : c.liveCells ≤ r.peak := by
  cases program with
  | nil =>
    have hr := Option.some.inj (show some ⟨c, 0, c.liveCells⟩ = some r from h)
    rw [← hr]
  | cons op rest =>
    cases he : applyOperation M readOutput op c with
    | none => simp [executeHistory, he] at h
    | some next =>
      cases hr : executeHistory M readOutput rest next with
      | none => simp [executeHistory, he, hr] at h
      | some result =>
        have hresult : (⟨result.final, op.ticks width + result.ticks, max c.liveCells result.peak⟩ :
            HistoryExecution Q A width) = r := by simpa [executeHistory, he, hr] using h
        rw [← hresult]
        exact le_max_left _ _

/-- Sequential composition adds the tick counts and takes the maximum of the two peaks. -/
theorem executeHistory_append (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (a b : List HistoryOperation)
    (c : HistoryConfiguration Q A width) :
    executeHistory M readOutput (a ++ b) c = (do
      let first ← executeHistory M readOutput a c
      let second ← executeHistory M readOutput b first.final
      pure ⟨second.final, first.ticks + second.ticks, max first.peak second.peak⟩) := by
  induction a generalizing c with
  | nil =>
    cases hb : executeHistory M readOutput b c with
    | none => simp [executeHistory, hb]
    | some r =>
      simp [executeHistory, hb, max_eq_right (initial_liveCells_le_peak M readOutput b c r hb)]
  | cons op rest ih =>
    simp only [List.cons_append, executeHistory, Option.bind_eq_bind, Option.pure_def]
    cases he : applyOperation M readOutput op c with
    | none => rfl
    | some next =>
      simp only [Option.bind_some]
      rw [ih]
      cases ha : executeHistory M readOutput rest next with
      | none => simp
      | some first =>
        cases hb : executeHistory M readOutput b first.final with
        | none => simp [hb]
        | some second => simp [hb, Nat.add_assoc, max_assoc]

/-- The reported tick count agrees with the charges of the executed operations. -/
theorem executeHistory_ticks (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (program : List HistoryOperation)
    (c : HistoryConfiguration Q A width) (r : HistoryExecution Q A width)
    (h : executeHistory M readOutput program c = some r) :
    r.ticks = (program.map (HistoryOperation.ticks width)).sum := by
  induction program generalizing c r with
  | nil =>
    have hr := Option.some.inj (show some ⟨c, 0, c.liveCells⟩ = some r from h)
    rw [← hr]
    rfl
  | cons op rest ih =>
    cases he : applyOperation M readOutput op c with
    | none => simp [executeHistory, he] at h
    | some next =>
      cases hf : executeHistory M readOutput rest next with
      | none => simp [executeHistory, he, hf] at h
      | some suffix =>
        have hr : (⟨suffix.final, op.ticks width + suffix.ticks, max c.liveCells suffix.peak⟩ :
            HistoryExecution Q A width) = r := by simpa [executeHistory, he, hf] using h
        simp [← hr, ih next suffix hf]

/-- The Bennett schedule computes, copies the result, and reverses the computation. -/
def bennettProgram (steps : ℕ) : List HistoryOperation :=
  List.replicate steps .compute ++ [.copy] ++ List.replicate steps .uncompute

/-- Observe just the final configuration from the profiled execution. -/
private noncomputable def finalConfiguration (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (program : List HistoryOperation)
    (c : HistoryConfiguration Q A width) : Option (HistoryConfiguration Q A width) :=
  (executeHistory M readOutput program c).map HistoryExecution.final

/-- Projecting the final configuration preserves execution of the first operation. -/
private theorem finalConfiguration_cons (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (op : HistoryOperation)
    (rest : List HistoryOperation) (c : HistoryConfiguration Q A width) :
    finalConfiguration M readOutput (op :: rest) c =
      (applyOperation M readOutput op c).bind (finalConfiguration M readOutput rest) := by
  simp only [finalConfiguration, executeHistory, Option.bind_eq_bind, Option.pure_def]
  cases applyOperation M readOutput op c with
  | none => rfl
  | some next =>
    simp only [Option.bind_some, finalConfiguration]
    cases executeHistory M readOutput rest next <;> rfl

/-- Projecting the final configuration commutes with program concatenation. -/
private theorem finalConfiguration_append (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (a b : List HistoryOperation)
    (c : HistoryConfiguration Q A width) :
    finalConfiguration M readOutput (a ++ b) c =
      (finalConfiguration M readOutput a c).bind (finalConfiguration M readOutput b) := by
  unfold finalConfiguration
  rw [executeHistory_append]
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases executeHistory M readOutput a c with
  | none => rfl
  | some first =>
    simp only [Option.map_some, Option.bind_some]
    cases executeHistory M readOutput b first.final <;> rfl

/-- The forward phase logs exactly the iterated local computation. -/
private theorem finalConfiguration_compute (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (n : ℕ)
    (c : HistoryConfiguration Q A width) :
    finalConfiguration M readOutput (List.replicate n .compute) c = some ((pushHistory M)^[n] c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, finalConfiguration_cons, Function.iterate_succ_apply]
    exact ih (pushHistory M c)

/-- The logged computation rewinds after a change to the output bank. -/
private theorem finalConfiguration_uncompute (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (n : ℕ)
    (c : HistoryConfiguration Q A width) (output : Fin width → Bool) :
    finalConfiguration M readOutput (List.replicate n .uncompute)
      { (pushHistory M)^[n] c with output } = some { c with output } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, finalConfiguration_cons, Function.iterate_succ_apply']
    have hpop : popHistory M { pushHistory M ((pushHistory M)^[n] c) with output } =
        some { (pushHistory M)^[n] c with output } :=
      popHistory_pushHistory M { (pushHistory M)^[n] c with output }
    simp only [applyOperation, hpop, Option.bind_some]
    exact ih

/-- Forward simulation advances the source computation by exactly the supplied number of steps. -/
theorem iterate_pushHistory_work (M : Machine Q A) (n : ℕ) (c : HistoryConfiguration Q A width) :
    ((pushHistory M)^[n] c).work = (step M)^[n] c.work := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', pushHistory, ih]

/-- Exactly one history cell is retained for every forward transition. -/
theorem iterate_pushHistory_history_length (M : Machine Q A) (n : ℕ)
    (c : HistoryConfiguration Q A width) :
    ((pushHistory M)^[n] c).history.length = c.history.length + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', pushHistory, ih, Nat.add_assoc]

/-- Clean execution restores the input work tape, head, control and history. The separate output
bank accumulates the selected result by exclusive-or, and the execution costs exactly
`2 * n + width` ticks. -/
theorem executeHistory_bennett (M : Machine Q A)
    (readOutput : Configuration Q A → Fin width → Bool) (n : ℕ)
    (c : HistoryConfiguration Q A width) :
    ∃ r, executeHistory M readOutput (bennettProgram n) c = some r ∧
      r.final = { c with output := fun i =>
        if (readOutput ((step M)^[n] c.work) i) then !(c.output i) else c.output i } ∧
      r.ticks = 2 * n + width := by
  have hout : ((pushHistory M)^[n] c).output = c.output := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', pushHistory, ih]
  have he : finalConfiguration M readOutput (bennettProgram n) c =
      some { c with output := fun i =>
        if (readOutput ((step M)^[n] c.work) i) then !(c.output i) else c.output i } := by
    unfold bennettProgram
    rw [finalConfiguration_append, finalConfiguration_append, finalConfiguration_compute]
    simp only [Option.bind_some, finalConfiguration_cons, applyOperation]
    change finalConfiguration M readOutput (List.replicate n .uncompute)
      (copyOutput readOutput ((pushHistory M)^[n] c)) = _
    unfold copyOutput
    rw [finalConfiguration_uncompute, iterate_pushHistory_work, hout]
  unfold finalConfiguration at he
  cases hr : executeHistory M readOutput (bennettProgram n) c with
  | none => simp [hr] at he
  | some r =>
    refine ⟨r, rfl, by simpa [hr] using he, ?_⟩
    rw [executeHistory_ticks M readOutput _ c r hr]
    simp [bennettProgram, List.map_replicate, List.sum_replicate, HistoryOperation.ticks]
    omega

end Qatlib.Foundations.QtmMachines.ReversibleOps
