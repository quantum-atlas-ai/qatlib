/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Logic.Relation

/-!
# Universal solutions of substring equations

A system of equal-length substring equations forces an equivalence relation on
character positions. Its classes supply a universal alphabet in the sense of
[KociumakaEtAl2024ApproxMatch], Definition 4.1.
-/

@[expose] public section

namespace Qatlib.Concepts.SubstringEq.Universal

/-- Two length-`width` windows within an `n`-letter string. -/
structure Equation (n : Nat) where
  left : Nat
  right : Nat
  width : Nat
  leftBound : left + width ≤ n
  rightBound : right + width ≤ n

/-- The position in the left window at a given relative offset. -/
def Equation.leftAt {n : Nat} (e : Equation n) (i : Fin e.width) : Fin n :=
  ⟨e.left + i.val, by have := e.leftBound; have := i.isLt; omega⟩

/-- The position in the right window at the same relative offset. -/
def Equation.rightAt {n : Nat} (e : Equation n) (i : Fin e.width) : Fin n :=
  ⟨e.right + i.val, by have := e.rightBound; have := i.isLt; omega⟩

/-- A solution assigns equal letters to each pair identified by an equation. -/
def Satisfies {n : Nat} {α : Type} (system : List (Equation n))
    (text : Fin n → α) : Prop :=
  ∀ e ∈ system, ∀ i, text (e.leftAt i) = text (e.rightAt i)

/-- A generating edge connects the corresponding positions of one equation. -/
def EquationEdge {n : Nat} (system : List (Equation n)) (x y : Fin n) : Prop :=
  ∃ e ∈ system, ∃ i, x = e.leftAt i ∧ y = e.rightAt i

/-- Substring equations force exactly the equivalence closure of the edges. -/
def forcedEquality {n : Nat} (system : List (Equation n)) : Setoid (Fin n) :=
  Relation.EqvGen.setoid (EquationEdge system)

/-- Every solution sends any forced pair to the same letter. -/
theorem eq_of_forced {n : Nat} {α : Type} {system : List (Equation n)}
    {text : Fin n → α} (valid : Satisfies system text) {x y : Fin n}
    (forced : (forcedEquality system).r x y) : text x = text y := by
  change Relation.EqvGen (EquationEdge system) x y at forced
  induction forced with
  | rel _ _ edge =>
    obtain ⟨e, member, i, rfl, rfl⟩ := edge
    exact valid e member i
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The universal string sends each position to its equivalence class. -/
def universalSolution {n : Nat} (system : List (Equation n))
    (i : Fin n) : Quotient (forcedEquality system) :=
  Quotient.mk _ i

/-- Every equation is satisfied by the quotient string. -/
theorem universal_solution_satisfies {n : Nat} (system : List (Equation n)) :
    Satisfies system (universalSolution system) := by
  intro e member i
  apply Quotient.sound
  change Relation.EqvGen (EquationEdge system) (e.leftAt i) (e.rightAt i)
  exact Relation.EqvGen.rel _ _ ⟨e, member, i, rfl, rfl⟩

/-- Any other solution is a letter-to-letter image of the universal string. -/
theorem factors_through_universal {n : Nat} {α : Type}
    {system : List (Equation n)} {text : Fin n → α} (valid : Satisfies system text) :
    ∃ translate : Quotient (forcedEquality system) → α,
      ∀ i, translate (universalSolution system i) = text i := by
  exact ⟨Quotient.lift text (fun _ _ forced => eq_of_forced valid forced), fun _ => rfl⟩

/-- The universal alphabet identifies two letters precisely when every
solution identifies the corresponding positions. -/
theorem universal_eq_iff_all_solutions {n : Nat} (system : List (Equation n))
    (x y : Fin n) :
    universalSolution system x = universalSolution system y ↔
      ∀ (α : Type) (text : Fin n → α), Satisfies system text → text x = text y := by
  constructor
  · intro same α text valid
    obtain ⟨translate, translated⟩ := factors_through_universal valid
    rw [← translated x, ← translated y, same]
  · intro all
    exact all _ _ (universal_solution_satisfies system)

end Qatlib.Concepts.SubstringEq.Universal
