module

import Qatlib.Concepts.BitWordCompiler.StackCost.StackMaterializationCost
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! # Materialize and clear a selected binary stack -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.StackMaterializationRegression

open Turing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.StackCost

/-- The two phases of a machine that writes and then clears a two-bit word. -/
inductive Phase where
  | write
  | clear

/-- Write two bits to bank zero and clear them on the next control step. -/
private def program : Phase → TM2.Stmt (fun _ : Fin 2 => Bool) Phase Unit
  | .write => .push 0 (fun _ => false) (.push 0 (fun _ => true) (.goto (fun _ => .clear)))
  | .clear => .pop 0 (fun _ _ => ()) (.pop 0 (fun _ _ => ()) .halt)

/-- The selected bank starts empty and the other bank holds an independent word. -/
private def first : TM2.Cfg (fun _ : Fin 2 => Bool) Phase Unit :=
  ⟨some .write, (), fun k => if k = 0 then [] else [true, false, true]⟩

/-- The actual checkpoint after the two pushes. -/
private def middle : TM2.Cfg (fun _ : Fin 2 => Bool) Phase Unit :=
  TM2.stepAux (program .write) first.var first.stk

/-- The actual final configuration after the two pops. -/
private def last : TM2.Cfg (fun _ : Fin 2 => Bool) Phase Unit :=
  TM2.stepAux (program .clear) middle.var middle.stk

/-- On a single execution, bank zero receives two bits and is cleared again.
The unselected stack is preserved, and the materialization and cleanup lower bounds
are both charged against the corresponding run clock. -/
theorem write_and_clear :
    middle.stk 0 = [true, false] ∧ last.stk 0 = [] ∧
    last.stk 1 = [true, false, true] ∧
    stackSweepPotential ({0} : Finset (Fin 2)) middle.stk = 8 ∧
    stackRunClock program 1 first = 9 ∧ stackRunClock program 2 first = 18 ∧
    8 ≤ stackRunClock program 1 first ∧ 16 ≤ stackRunClock program 2 first := by
  have write : stackRun program 1 first = some middle := rfl
  have clear : stackRun program 1 middle = some last := rfl
  let banks : Finset (Fin 2) := {0}
  have emptyFirst : ∀ k ∈ banks, first.stk k = [] := by
    intro k hk
    obtain rfl := Finset.mem_singleton.mp hk
    rfl
  have emptyLast : ∀ k ∈ banks, last.stk k = [] := by
    intro k hk
    obtain rfl := Finset.mem_singleton.mp hk
    rfl
  have writeCost := stackRunClock_materialization program banks 1 first middle write emptyFirst
  have totalCost := stackRunClock_materialize_and_clear
    program banks 1 1 first middle last write clear emptyFirst emptyLast
  simp only [banks, Finset.sum_singleton, Finset.card_singleton, Nat.one_mul] at writeCost totalCost
  have potential : stackSweepPotential ({0} : Finset (Fin 2)) middle.stk = 8 :=
    (Finset.sum_singleton (fun k => (middle.stk k).length ^ 2 + 2 * (middle.stk k).length) 0).trans rfl
  exact ⟨rfl, rfl, rfl, potential, rfl, rfl, writeCost, totalCost⟩

end QatlibTests.StackMaterializationRegression
