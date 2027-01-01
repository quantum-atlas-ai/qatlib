/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.OddFibers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Replacing every cell of the outer square by a Latin block

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A B : Type} {t : ℕ} {i j : Fin 3}

/-- Read the outer labels. -/
def high (x : Fin 3 → A × B) : Fin 3 → A := fun i => (x i).1

/-- Read the labels within a block. -/
def low (x : Fin 3 → A × B) : Fin 3 → B := fun i => (x i).2

/-- Pair outer and inner labels in the same direction. -/
def combine (x : Fin 3 → A) (y : Fin 3 → B) : Fin 3 → A × B := fun i => (x i,y i)

/-- A block may use its own Latin square, determined by all three
outer labels. -/
def composite (L : Board A) (P : (Fin 3 → A) → Board B) : Board (A × B) where
  valid := fun z => L.valid (high z) ∧ (P (high z)).valid (low z)
  fill := by
    intro i j h a b
    let x := meetAt L h a.1 b.1
    let y := meetAt (P x.val) h a.2 b.2
    refine ⟨combine x.val y.val,⟨⟨x.property,y.property⟩,
      Prod.ext (left L h _ _) (left (P x.val) h _ _),
      Prod.ext (right L h _ _) (right (P x.val) h _ _)⟩,?_⟩
    rintro z ⟨⟨hx,hy⟩,ha,hb⟩
    have fx : high z = x.val := (L.fill i j h a.1 b.1).choose_spec.2 _
      ⟨hx,congrArg Prod.fst ha,congrArg Prod.fst hb⟩
    rw [fx] at hy
    have fy : low z = y.val := ((P x.val).fill i j h a.2 b.2).choose_spec.2 _
      ⟨hy,congrArg Prod.snd ha,congrArg Prod.snd hb⟩
    exact congrArg₂ combine fx fy

/-- First-layer cells use the separating square and second-layer cells
use the square with constant score. -/
def block (P Q : Board B) (x : Fin 3 → High t) : Board B :=
  if total x = 2*t then P else Q

/-- An odd number of blocks in each line. -/
def expand (t : ℕ) (P Q : Board B) :=
  composite (outer t) (block P Q)

/-- Outer projection and splicing commute. -/
theorem high_splice (x y : Fin 3 → A × B) (i : Fin 3) :
    high (splice x y i) = splice (high x) (high y) i := by
  funext j
  by_cases h : j = i <;> simp [high,splice,h]

/-- Inner projection and splicing commute. -/
theorem low_splice (x y : Fin 3 → A × B) (i : Fin 3) :
    low (splice x y i) = splice (low x) (low y) i := by
  funext j
  by_cases h : j = i <;> simp [low,splice,h]

/-- Splicing a triple with itself leaves it unchanged. -/
theorem splice_self (x : Fin 3 → A) (i : Fin 3) : splice x x i = x := by
  funext j
  by_cases h : j = i <;> simp [splice,h]

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
