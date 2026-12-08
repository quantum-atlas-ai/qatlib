/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Computability.TuringMachine.Computable
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockWireNormalize

@[expose] public section

/-!
# Comparing two binary wire fields on finite stacks

This stage consumes one marked binary field from each stack. It keeps
the unused suffixes and reports equality in a finite state. The number
of transitions is one plus the larger binary field length.
-/

set_option autoImplicit false

open Turing
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

namespace NativeCmp

/-- Compare two fields, or finish consuming the longer field. -/
inductive Label where
  | both
  | drain (right : Bool)
  deriving DecidableEq, Fintype

/-- The saved equality bit and the two temporary symbols. -/
abbrev Memory := Bool × Bool × Bool

/-- A comparison verdict with the scratch symbols reset. -/
def verdict (agree : Bool) : Memory := (agree, false, false)

/-- The finite program pairs field digits and drains the longer field
if the two terminators occur at different positions. -/
def program : Label → TM2.Stmt (fun _ : Bool => Bool) Label Memory
  | .both =>
    pop false (fun s b => (s.1, b.getD false, false)) <|
      pop true (fun s b => (s.1, s.2.1, b.getD false)) <|
        branch (fun s => s.2.1)
          (branch (fun s => s.2.2)
            (pop false (fun s b => (s.1, b.getD false, false)) <|
              pop true (fun s b => verdict (s.1 && (s.2.1 == b.getD false))) <|
                goto (fun _ => .both))
            (pop false (fun _ _ => verdict false) (goto (fun _ => .drain false))))
          (branch (fun s => s.2.2)
            (pop true (fun _ _ => verdict false) (goto (fun _ => .drain true)))
            (load (fun s => verdict s.1) halt))
  | .drain right =>
    pop right (fun s b => (s.1, b.getD false, false)) <|
      branch (fun s => s.2.1)
        (pop right (fun _ _ => verdict false) (goto (fun _ => .drain right)))
        (load (fun _ => verdict false) halt)

/-- The comparison uses only two binary stacks and a finite control. -/
abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Label
  main := .both
  σ := Memory
  initialState := verdict true
  m := program

/-- Show the two stack contents in their fixed order. -/
def contents (left right : List Bool) : Bool → List Bool
  | false => left
  | true => right

/-- A native configuration with its comparison verdict. -/
def cfg (label : Option Label) (agree : Bool) (left right : List Bool) : machine.Cfg :=
  ⟨label, verdict agree, contents left right⟩

/-- Exactly the given number of native transitions connects two configurations. -/
def At (steps : ℕ) (a b : machine.Cfg) : Prop :=
  (flip bind machine.step)^[steps] (some a) = some b

/-- Consecutive native executions add their counts. -/
theorem At.append {m n : ℕ} {a b c : machine.Cfg} (h : At m a b) (g : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, g]

/-- Lift one machine transition to the exact execution relation. -/
theorem At.one {a b : machine.Cfg} (h : machine.step a = some b) : At 1 a b := h

/-- Updating the left stack leaves the right one unchanged. -/
private theorem upd_left (left right input : List Bool) :
    Function.update (contents left right) false input = contents input right := by
  funext i
  cases i <;> rfl

/-- Updating the right stack leaves the left one unchanged. -/
private theorem upd_right (left right input : List Bool) :
    Function.update (contents left right) true input = contents left input := by
  funext i
  cases i <;> rfl

attribute [local simp] cfg verdict FinTM2.step program Turing.TM2.step Turing.TM2.stepAux
  upd_left upd_right contents.eq_1 contents.eq_2 keyCode

local macro "cmp_step" : tactic => `(tactic| (apply At.one; simp; rfl))

/-- Draining one side consumes precisely its marked field and keeps the
other stack intact. -/
private theorem drain_runs (right : Bool) (key : Key) (leftTail rightTail : List Bool) :
    At (key.length + 1)
      (cfg (some (.drain right)) false
        (if right then leftTail else keyCode key ++ leftTail)
        (if right then keyCode key ++ rightTail else rightTail))
      (cfg none false leftTail rightTail) := by
  induction key with
  | nil =>
    cases right <;> cmp_step
  | cons b key ih =>
    have h : At 1
        (cfg (some (.drain right)) false
          (if right then leftTail else keyCode (b :: key) ++ leftTail)
          (if right then keyCode (b :: key) ++ rightTail else rightTail))
        (cfg (some (.drain right)) false
          (if right then leftTail else keyCode key ++ leftTail)
          (if right then keyCode key ++ rightTail else rightTail)) := by
      cases right <;> cmp_step
    simpa only [List.length_cons, Nat.add_comm 1 (key.length + 1)] using h.append ih

/-- The actual finite machine compares opaque binary addresses,
consumes precisely both fields, and keeps both unused suffixes. -/
theorem compares (left right : Key) (leftTail rightTail : List Bool) (agree : Bool) :
    At (max left.length right.length + 1)
      (cfg (some .both) agree (keyCode left ++ leftTail) (keyCode right ++ rightTail))
      (cfg none (agree && decide (left = right)) leftTail rightTail) := by
  induction left generalizing right agree with
  | nil =>
    cases right with
    | nil => cmp_step
    | cons b right =>
      have h : At 1 (cfg (some .both) agree
          (keyCode [] ++ leftTail) (keyCode (b :: right) ++ rightTail))
          (cfg (some (.drain true)) false leftTail (keyCode right ++ rightTail)) := by
        cmp_step
      have hg := drain_runs true right leftTail rightTail
      have hrun := h.append hg
      simpa [Nat.add_comm 1 (right.length + 1)] using hrun
  | cons a left ih =>
    cases right with
    | nil =>
      have h : At 1 (cfg (some .both) agree
          (keyCode (a :: left) ++ leftTail) (keyCode [] ++ rightTail))
          (cfg (some (.drain false)) false (keyCode left ++ leftTail) rightTail) := by
        cmp_step
      have hg := drain_runs false left leftTail rightTail
      have hrun := h.append hg
      simp only [List.length_nil, List.length_cons, Nat.zero_le, max_eq_left,
        List.cons_ne_nil, decide_false, Bool.and_false]
      simpa only [Nat.add_comm 1 (left.length + 1)] using hrun
    | cons b right =>
      have h : At 1 (cfg (some .both) agree
          (keyCode (a :: left) ++ leftTail) (keyCode (b :: right) ++ rightTail))
          (cfg (some .both) (agree && (a == b)) (keyCode left ++ leftTail) (keyCode right ++ rightTail)) := by
        cmp_step
      have hrun := h.append (ih right (agree && (a == b)))
      have hbits : ((agree && (a == b)) && decide (left = right)) =
          (agree && decide (a :: left = b :: right)) := by
        by_cases hab : a = b <;> by_cases hlr : left = right <;> simp [hab, hlr]
      have ht : 1 + (max left.length right.length + 1) =
          max (a :: left).length (b :: right).length + 1 := by
        simp only [List.length_cons]
        omega
      simpa only [hbits, ht] using hrun

end NativeCmp

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
