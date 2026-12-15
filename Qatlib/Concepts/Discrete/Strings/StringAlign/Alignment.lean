/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Data.Nat.Find

/-!
# Bounded string access and edit alignments

The query model and the three alignment steps in [GibneyEtAl2023BoundedEdit],
Section 2. The query action is given on basis labels, and alignments record their
exact edit cost.
-/

@[expose] public section

namespace Qatlib.Concepts.StringAlign.Alignment

/-- XOR of two finite bit registers. -/
def xorRegister {width : Nat} (a b : Fin width → Bool) : Fin width → Bool :=
  fun j => a j ^^ b j

/-- The indexed input oracle on basis labels, leaving the address unchanged. -/
def symbolQuery {n width : Nat} (text : Fin n → Fin width → Bool)
    (registers : Fin n × (Fin width → Bool)) : Fin n × (Fin width → Bool) :=
  (registers.1, xorRegister registers.2 (text registers.1))

/-- Applying the XOR query twice restores both registers. -/
theorem symbol_query_involutive {n width : Nat} (text : Fin n → Fin width → Bool) :
    ∀ registers, symbolQuery text (symbolQuery text registers) = registers := by
  intro ⟨i, b⟩
  apply Prod.ext
  · rfl
  · funext j
    change ((b j ^^ text i j) ^^ text i j) = b j
    cases b j <;> cases text i j <;> rfl

/-- A fragment of length `len` starting at the zero-based offset `i`. -/
def fragment {α : Type} (text : List α) (i len : Nat) : List α :=
  (text.drop i).take len

/-- An insertion, deletion or diagonal step consumes the indicated symbols.
Equal diagonal symbols contribute zero cost. -/
inductive Align {α : Type} [DecidableEq α] : List α → List α → Nat → Prop where
  | empty : Align [] [] 0
  | delete {x : α} {xs ys : List α} {cost : Nat} :
      Align xs ys cost → Align (x :: xs) ys (cost + 1)
  | insert {y : α} {xs ys : List α} {cost : Nat} :
      Align xs ys cost → Align xs (y :: ys) (cost + 1)
  | diagonal {x y : α} {xs ys : List α} {cost : Nat} :
      Align xs ys cost → Align (x :: xs) (y :: ys) (cost + if x = y then 0 else 1)

/-- A minimum edit cost has a witness and bounds every competing alignment. -/
def Optimal {α : Type} [DecidableEq α] (xs ys : List α) (cost : Nat) : Prop :=
  Align xs ys cost ∧ ∀ candidate, Align xs ys candidate → cost ≤ candidate

/-- Joining two alignments adds their costs. -/
theorem align_append {α : Type} [DecidableEq α] {xs ys us vs : List α} {a b : Nat}
    (first : Align xs ys a) (second : Align us vs b) :
    Align (xs ++ us) (ys ++ vs) (a + b) := by
  induction first with
  | empty => simpa using second
  | delete _ ih =>
    simpa [Nat.add_right_comm] using Align.delete ih
  | insert _ ih =>
    simpa [Nat.add_right_comm] using Align.insert ih
  | diagonal _ ih =>
    simpa [Nat.add_right_comm] using Align.diagonal ih

/-- A complete alignment bounds the difference between both string lengths. -/
theorem length_le_add_edit_cost {α : Type} [DecidableEq α]
    {xs ys : List α} {cost : Nat} (alignment : Align xs ys cost) :
    xs.length ≤ ys.length + cost ∧ ys.length ≤ xs.length + cost := by
  induction alignment with
  | empty => simp
  | delete _ ih => simp only [List.length_cons]; omega
  | insert _ ih => simp only [List.length_cons]; omega
  | diagonal _ ih => simp only [List.length_cons]; omega

/-- There is a minimum-cost alignment between any two finite strings. -/
theorem optimal_exists {α : Type} [DecidableEq α] (xs ys : List α) :
    ∃ cost, Optimal xs ys cost := by
  classical
  have deleteAll : Align xs [] xs.length := by
    induction xs with
    | nil => exact Align.empty
    | cons _ _ ih => exact Align.delete ih
  have insertAll : Align [] ys ys.length := by
    induction ys with
    | nil => exact Align.empty
    | cons _ _ ih => exact Align.insert ih
  have complete : Align xs ys (xs.length + ys.length) := by
    simpa using align_append deleteAll insertAll
  let existsCost : ∃ cost, Align xs ys cost := ⟨_, complete⟩
  exact ⟨Nat.find existsCost, Nat.find_spec existsCost,
    fun _ alignment => Nat.find_min' existsCost alignment⟩

end Qatlib.Concepts.StringAlign.Alignment
