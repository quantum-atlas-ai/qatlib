/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Reversible

@[expose] public section

/-! The ripple-carry incrementer adds one in little-endian binary, at arbitrary width. -/

namespace Qatlib.Concepts.CircuitExport

open Qatlib.Foundations.PureStateMath
open scoped Classical

/-- The carry from adding one reaches position i exactly when all lower bits were set. -/
def Carries {n : Nat} (i : Fin n) (x : Reg n) : Prop := ∀ j : Fin n, j < i → x j = true

instance {n : Nat} (i : Fin n) (x : Reg n) : Decidable (Carries i x) :=
  inferInstanceAs (Decidable (∀ j : Fin n, j < i → x j = true))

/-- Binary addition on the count least significant bits, preserving the higher register. -/
def plusOneLow {n : Nat} (count : Nat) (x : Reg n) : Reg n :=
  fun j => if j.val < count ∧ Carries j x then !(x j) else x j

private theorem carry_guard {n : Nat} (i : Fin n) (x : Reg n) :
    x ∘ View.slice 0 i.val (by have := i.isLt; omega : 0 + i.val ≤ n) =
      pattern (⟨2 ^ i.val - 1, by have := Nat.two_pow_pos i.val; omega⟩ : Fin (2 ^ i.val)) ↔
      Carries i x := by
  constructor
  · intro h j lt
    have e := congrFun h ⟨j.val, lt⟩
    simpa [View.slice, pattern, Fin.lt_def, lt] using e
  · intro h
    funext j
    simp only [Function.comp_apply, View.slice_zero_apply, pattern, Nat.testBit_two_pow_sub_one,
      decide_eq_true j.isLt]
    exact h _ j.isLt

private theorem carry_matrix {n : Nat} {slots : List Slot} (b : Bindings slots) (i : Fin n) :
    (carryStep i).matrix b = basisAction (fun x => if Carries i x then flipAt i x else x) := by
  unfold carryStep
  split
  · rename_i zero
    have live (x : Reg n) : Carries i x := fun j hj => by have := j.isLt; change j.val < i.val at hj; omega
    simp only [x_matrix, live, ite_true]
  · rw [Circuit.matrix, x_matrix, controlled_basisAction]
    · simp only [carry_guard]
    · intro x
      funext j
      have ne : View.slice 0 i.val (by have := i.isLt; omega : 0 + i.val ≤ n) j ≠ i := by
        intro eq
        have ev := congrArg Fin.val eq
        change 0 + j.val = i.val at ev
        have := j.isLt
        omega
      simp only [Function.comp_apply, flipAt, ite_eq_right ne]

private theorem plusOne_step {n k : Nat} (hk : k < n) (x : Reg n) :
    let i : Fin n := ⟨k,hk⟩
    plusOneLow k (if Carries i x then flipAt i x else x) = plusOneLow (k+1) x := by
  let i : Fin n := ⟨k,hk⟩
  change plusOneLow k (if Carries i x then flipAt i x else x) = plusOneLow (k+1) x
  funext j
  by_cases active : Carries i x
  · simp only [active, ite_true]
    by_cases small : j.val < k
    · have ne : j ≠ i := fun h => by change j.val < i.val at small; simp [h] at small
      have same : Carries j (flipAt i x) ↔ Carries j x := by
        unfold Carries
        apply forall_congr'
        intro u
        apply forall_congr'
        intro lt
        have earlier : u ≠ i := fun h => by have := Nat.lt_trans lt small; change u.val < i.val at this; simp [h] at this
        simp [flipAt, earlier]
      simp [plusOneLow, same, small, Nat.lt_succ_of_lt small, flipAt, ne]
    · by_cases eq : j = i
      · subst j
        simp [plusOneLow, i, active, flipAt]
      · have neq : j.val ≠ k := fun h => eq (Fin.ext h)
        have large : ¬j.val < k + 1 := by omega
        simp [plusOneLow, small, large, flipAt, eq]
  · simp only [active, ite_false]
    by_cases eq : j = i
    · subst j
      simp [plusOneLow, active]
    · have ne : j.val ≠ k := fun h => eq (Fin.ext h)
      have range : j.val < k + 1 ↔ j.val < k := by omega
      simp only [plusOneLow, range]

/-- The matrix of each partial increment is exactly its binary action. -/
theorem incrementLow_matrix {n : Nat} {slots : List Slot} (b : Bindings slots) (k : Nat) (hk : k ≤ n) :
    (incrementLow slots n k hk).matrix b = basisAction (plusOneLow k) := by
  induction k with
  | zero =>
    have unchanged (x : Reg n) : plusOneLow 0 x = x := by
      funext j
      simp [plusOneLow]
    ext r c
    simp [incrementLow, Circuit.matrix, basisAction, permMatrix, unchanged, Matrix.one_apply]
  | succ k ih =>
    rw [incrementLow, Circuit.matrix, ih, carry_matrix, basisAction_comp]
    congr 1
    funext x
    exact plusOne_step hk x

/-- On the complete register the generated operation implements modular binary increment. -/
theorem increment_matrix {n : Nat} {slots : List Slot} (b : Bindings slots) :
    (incrementCircuit slots n).matrix b = basisAction (plusOneLow n) :=
  incrementLow_matrix b n (Nat.le_refl n)

/-- Subtract one by borrowing through all lower zero bits. -/
def minusOne {n : Nat} (x : Reg n) : Reg n :=
  fun j => if ∀ i : Fin n, i < j → x i = false then !(x j) else x j

private theorem carry_becomes_borrow {n : Nat} (x : Reg n) (j : Fin n) :
    (∀ i : Fin n, i < j → plusOneLow n x i = false) ↔ Carries j x := by
  constructor
  · intro clear i earlier
    have bits (k : Nat) : ∀ (within : k < n), k < j.val → x ⟨k,within⟩ = true := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro within below
        have carry : Carries (⟨k,within⟩ : Fin n) x := fun l less =>
          ih l.val less l.isLt (Nat.lt_trans less below)
        have bit := clear ⟨k,within⟩ below
        simpa [plusOneLow, within, carry] using bit
    exact bits i.val i.isLt earlier
  · intro carry i earlier
    have prev : Carries i x := fun k h => carry k (lt_trans h earlier)
    simp [plusOneLow, i.isLt, prev, carry i earlier]

/-- Borrow propagation undoes carry propagation including modular wraparound. -/
theorem minus_after_plus {n : Nat} : Function.LeftInverse (minusOne (n := n)) (plusOneLow n) := by
  intro x
  funext j
  simp only [minusOne, carry_becomes_borrow]
  by_cases carry : Carries j x <;> simp [plusOneLow, j.isLt, carry]

/-- The actual adjoint of the exported increment subtracts one on every basis vector. -/
theorem decrement_matrix {n : Nat} {slots : List Slot} (b : Bindings slots) :
    (incrementCircuit slots n).adjoint.matrix b = basisAction minusOne := by
  rw [Circuit.matrix, increment_matrix]
  have left := minus_after_plus (n := n)
  have right := left.rightInverse_of_surjective (Finite.surjective_of_injective left.injective)
  ext row col
  by_cases forward : col = plusOneLow n row
  · have backward : row = minusOne col := by rw [forward, left]
    simp only [basisAction, permMatrix, Matrix.of_apply, Matrix.conjTranspose_apply,
      ite_eq_left forward, ite_eq_left backward, star_one]
  · have backward : row ≠ minusOne col := fun h => forward (by rw [h, right])
    simp [basisAction, permMatrix, Matrix.conjTranspose_apply, forward, backward]

end Qatlib.Concepts.CircuitExport
