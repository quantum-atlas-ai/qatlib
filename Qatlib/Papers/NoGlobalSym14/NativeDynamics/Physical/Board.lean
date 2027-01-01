/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.ParamFacts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Latin square graphs as three parallel classes

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

/-- A Latin square represented by the triples (row,column,symbol)
of its cells. Two coordinates in different directions specify a unique
cell. The three directions play symmetric roles. -/
structure Board (A : Type) where
  valid : (Fin 3 → A) → Prop
  fill : ∀ i j : Fin 3, i ≠ j → ∀ a b : A,
    ∃! x, valid x ∧ x i = a ∧ x j = b

/-- Vertices are the actual cells of the square. -/
abbrev Cell {A : Type} (L : Board A) := {x // L.valid x}

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

/-- Use two coordinates to identify a cell. -/
theorem determine (h : i ≠ j) {x y : Cell L} (hi : x.val i = y.val i)
    (hj : x.val j = y.val j) : x = y :=
  Subtype.ext ((L.fill i j h (y.val i) (y.val j)).unique
    ⟨x.property,hi,hj⟩ ⟨y.property,rfl,rfl⟩)

/-- The intersection of two lines in different directions. -/
def meetAt (L : Board A) (h : i ≠ j) (a b : A) : Cell L :=
  ⟨(L.fill i j h a b).choose,(L.fill i j h a b).choose_spec.1.1⟩

/-- The intersection has the first given coordinate. -/
theorem left (L : Board A) (h : i ≠ j) (a b : A) : (meetAt L h a b).val i = a :=
  (L.fill i j h a b).choose_spec.1.2.1

/-- The intersection has the second given coordinate. -/
theorem right (L : Board A) (h : i ≠ j) (a b : A) : (meetAt L h a b).val j = b :=
  (L.fill i j h a b).choose_spec.1.2.2

/-- The full vertex set is in bijection with the ordered pairs of
labels in any two different directions. -/
def pairs (L : Board A) (h : i ≠ j) : Cell L ≃ A × A where
  toFun x := (x.val i,x.val j)
  invFun x := meetAt L h x.1 x.2
  left_inv _ := determine h (left L h _ _) (right L h _ _)
  right_inv _ := Prod.ext (left L h _ _) (right L h _ _)

/-- A finite set of labels induces a finite cell set. -/
instance cellFinite [Fintype A] (L : Board A) : Fintype (Cell L) :=
  Fintype.ofEquiv _ (pairs L (by decide : (0:Fin 3) ≠ 1)).symm

/-- Vertex count of a Latin square graph. -/
theorem order [Fintype A] (L : Board A) :
    Fintype.card (Cell L) = (Fintype.card A)^2 := by
  rw [Fintype.card_congr (pairs L (by decide : (0:Fin 3) ≠ 1)),Fintype.card_prod,pow_two]

/-- A row, column or symbol class. -/
abbrev Line (L : Board A) (i : Fin 3) (a : A) := {x : Cell L // x.val i = a}

/-- Parametrization of a line by any other direction. -/
def onLine (L : Board A) (h : i ≠ j) (a : A) : Line L i a ≃ A where
  toFun x := x.val.val j
  invFun b := ⟨meetAt L h a b,left L h _ _⟩
  left_inv x := Subtype.ext (determine h ((left L h _ _).trans x.property.symm) (right L h _ _))
  right_inv _ := right L h _ _

/-- Each line uses every label in another direction exactly once. -/
theorem length [Fintype A] [DecidableEq A] (L : Board A) (i : Fin 3) (a : A) :
    Fintype.card (Line L i a) = Fintype.card A := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact Fintype.card_congr (onLine L hj.symm a)

/-- The graph in the cited Latin square construction. -/
def graph (L : Board A) : SimpleGraph (Cell L) where
  Adj x y := x ≠ y ∧ ∃ i, x.val i = y.val i
  symm := by
    constructor
    rintro _ _ ⟨h,i,e⟩
    exact ⟨h.symm,i,e.symm⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

/-- Finite decision by the three coordinate comparisons. -/
instance graphDecidable [DecidableEq A] (L : Board A) : DecidableRel (graph L).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ∃ i, x.val i = y.val i))

/-- Every adjacent pair determines a unique line. -/
theorem direction {x y : Cell L} (h : (graph L).Adj x y) :
    ∃! i, x.val i = y.val i := by
  obtain ⟨i,he⟩ := h.2
  exact ⟨i,he,fun j hj => Classical.byContradiction fun hn => h.1 (determine hn hj he)⟩

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
