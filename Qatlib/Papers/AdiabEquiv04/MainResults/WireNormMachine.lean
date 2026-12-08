/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.WireBulkMachine
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireFindMachine

@[expose] public section

/-!
# Finite control for serial wire normalization

The input is the gate sequence's marked binary wire fields. The
normalized output has unary fields for the register width, adjacent
clock edge count, and the successive first-occurrence ranks.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm

/-- The search stacks and five stacks for the shared table, output
reversal, width, gate count, and final output. -/
abbrev Stack := NativeFind.Stack ⊕ Fin 5

/-- Finite control for input copying, search, serial iteration, and output. -/
inductive Label where
  | initial (phase : Bool)
  | check (odd : Bool)
  | table (odd phase : Bool)
  | search (odd : Bool) (phase : NativeFind.Label)
  | clear (odd : Bool)
  | skip (odd : Bool)
  | emit (odd : Bool)
  | clearTable
  | payload
  | edges
  | width
  deriving DecidableEq, Fintype

/-- The initial copy uses the raw query stack, the shared working
stack, and the permanent table stack. -/
def initOrder : Stack ≃ Fin 3 ⊕ Fin 7 where
  toFun
    | .inl (.inl i) => if i = 2 then .inr 0 else .inl i
    | .inl (.inr j) => .inr (if j = 0 then 1 else 2)
    | .inr k => if k = 0 then .inl 2 else .inr ⟨k.val + 2, by omega⟩
  invFun
    | .inl i => if i = 2 then .inr 0 else .inl (.inl i)
    | .inr j =>
      if j = 0 then .inl (.inl 2)
      else if j = 1 then .inl (.inr 0)
      else if j = 2 then .inl (.inr 1)
      else .inr ⟨j.val - 2, by omega⟩
  left_inv s := by
    rcases s with (i | j) | k
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases k <;> rfl
  right_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

/-- Later copies use the permanent table and place a fresh instance
in the search's candidate stack. -/
def tableOrder : Stack ≃ Fin 3 ⊕ Fin 7 where
  toFun
    | .inl (.inl i) =>
      if i = 1 then .inl 1 else .inr (if i = 0 then 0 else 1)
    | .inl (.inr j) => if j = 0 then .inl 2 else .inr 2
    | .inr k => if k = 0 then .inl 0 else .inr ⟨k.val + 2, by omega⟩
  invFun
    | .inl i =>
      if i = 0 then .inr 0 else if i = 1 then .inl (.inl 1) else .inl (.inr 0)
    | .inr j =>
      if j = 0 then .inl (.inl 0)
      else if j = 1 then .inl (.inl 2)
      else if j = 2 then .inl (.inr 1)
      else .inr ⟨j.val - 2, by omega⟩
  left_inv s := by
    rcases s with (i | j) | k
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases k <;> rfl
  right_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl

/-- The serial normalizer compares opaque binary keys before emitting
any unary index, so no numeric source address is expanded. -/
def program : Label → TM2.Stmt (fun _ : Stack => Bool) Label NativeCmp.Memory
  | .initial phase =>
    extendBoolStatement (fun j => initOrder.symm (.inl j)) Label.initial
      (.check false) (NativeBulk.program phase)
  | .check odd =>
    peek (.inl (.inl 0)) (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.1)
        (load (fun _ => NativeCopy.save none) (goto (fun _ => .table odd false)))
        (goto (fun _ => .clearTable))
  | .table odd phase =>
    extendBoolStatement (fun j => tableOrder.symm (.inl j)) (Label.table odd)
      (.search odd NativeFind.beginCopy) (NativeBulk.program phase)
  | .search odd phase =>
    extendBoolStatement Sum.inl (Label.search odd) (.clear odd) (NativeFind.program phase)
  | .clear odd =>
    pop (.inl (.inr 0)) (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.1)
        (load (fun _ => NativeCopy.save none) (goto (fun _ => .clear odd)))
        (goto (fun _ => .skip odd))
  | .skip odd =>
    pop (.inl (.inl 0)) (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.2.1)
        (pop (.inl (.inl 0)) (fun _ _ => NativeCopy.save none) (goto (fun _ => .skip odd)))
        (push (.inr 2) (fun _ => true) <|
          load (fun _ => NativeCopy.save none) <|
            if odd then push (.inr 3) (fun _ => true) (goto (fun _ => .emit odd))
            else goto (fun _ => .emit odd))
  | .emit odd =>
    pop (.inl (.inr 1)) (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.1)
        (push (.inr 1) (fun _ => true) <|
          load (fun _ => NativeCopy.save none) (goto (fun _ => .emit odd)))
        (push (.inr 1) (fun _ => false) (goto (fun _ => .check (!odd))))
  | .clearTable =>
    pop (.inr 0) (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.1)
        (load (fun _ => NativeCopy.save none) (goto (fun _ => .clearTable)))
        (goto (fun _ => .payload))
  | .payload =>
    pop (.inr 1) (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.1)
        (push (.inr 4) (fun s => s.2.1) <|
          load (fun _ => NativeCopy.save none) (goto (fun _ => .payload)))
        (push (.inr 4) (fun _ => false) <|
          pop (.inr 3) (fun _ _ => NativeCopy.save none) (goto (fun _ => .edges)))
  | .edges =>
    pop (.inr 3) (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.1)
        (push (.inr 4) (fun _ => true) <|
          load (fun _ => NativeCopy.save none) (goto (fun _ => .edges)))
        (push (.inr 4) (fun _ => false) (goto (fun _ => .width)))
  | .width =>
    pop (.inr 2) (fun _ b => NativeCopy.save b) <|
      branch (fun s => s.1)
        (push (.inr 4) (fun _ => true) <|
          load (fun _ => NativeCopy.save none) (goto (fun _ => .width))) halt

/-- One finite machine controls all searches and serialization stages. -/
abbrev machine : FinTM2 where
  K := Stack
  k₀ := .inl (.inl 0)
  k₁ := .inr 4
  Γ _ := Bool
  Λ := Label
  main := .initial false
  σ := NativeCmp.Memory
  initialState := NativeCopy.save none
  m := program

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm
