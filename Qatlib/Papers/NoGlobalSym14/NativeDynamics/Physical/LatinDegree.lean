/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Board
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The degree of a Latin square graph

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

/-- Equality of two directions shared with a fixed distinct cell. -/
theorem unique {x y : Cell L} (he : x ≠ y) (hi : x.val i = y.val i)
    (hj : x.val j = y.val j) : i = j :=
  Classical.byContradiction fun hn => he (determine hn hi hj)

/-- The line in direction i with its base point removed. -/
abbrev Punctured (x : Cell L) (i : Fin 3) :=
  {z : Line L i (x.val i) // z ≠ ⟨x,rfl⟩}

/-- Projection back to vertices, retaining the missing-point guard. -/
theorem separate {x : Cell L} (z : Punctured x i) : z.val.val ≠ x :=
  fun h => z.property (Subtype.ext h)

/-- A neighbor is reached along exactly one punctured line. -/
def incident (x : Cell L) : (Σ i : Fin 3, Punctured x i) ≃ (graph L).neighborSet x := by
  let f : (Σ i : Fin 3, Punctured x i) → (graph L).neighborSet x :=
    fun ⟨i,z⟩ => ⟨z.val.val,(separate z).symm,i,z.val.property.symm⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,z⟩ ⟨j,u⟩ h
    have he : z.val.val = u.val.val := congrArg Subtype.val h
    have hi : i = j := unique (separate z) z.val.property
      ((congrArg (fun v : Cell L => v.val j) he).trans u.val.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext he))
  · rintro ⟨y,hxy⟩
    change x ≠ y ∧ ∃ i, x.val i = y.val i at hxy
    obtain ⟨hne,i,he⟩ := hxy
    exact ⟨⟨i,⟨⟨y,he.symm⟩,fun h => hne (congrArg Subtype.val h).symm⟩⟩,rfl⟩

variable [Fintype A] [DecidableEq A]

/-- Each class has n−1 alternative cells. -/
theorem punctured_card (x : Cell L) (i : Fin 3) :
    Fintype.card (Punctured x i) = Fintype.card A - 1 := by
  exact (Fintype.card_subtype_compl (· = (⟨x,rfl⟩ : Line L i (x.val i)))).trans
    (by rw [length,Fintype.card_subtype_eq])

/-- The three ways of being adjacent produce the exact degree. -/
theorem regular (L : Board A) :
    (graph L).IsRegularOfDegree (3*(Fintype.card A-1)) := by
  intro x
  rw [← card_neighborSet_eq_degree,← Fintype.card_congr (incident x),Fintype.card_sigma]
  simp only [punctured_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
