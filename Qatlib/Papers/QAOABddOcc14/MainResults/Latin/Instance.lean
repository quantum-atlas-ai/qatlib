/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Sharp
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Disjoint copies of a three-partite linear triple system

Each copy is indexed by the addition table of the cyclic group on D+1
elements. Encode its three parts in increasing order so it is an actual
instance of the original ordered-triple model.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Latin

open Incidence

variable {r D : ℕ}

/-- Copy and label within a single part. -/
abbrev Label (r D : ℕ) := Fin r × Fin (D+1)

/-- An equation is specified by its copy, first label and second label. -/
abbrev Row (r D : ℕ) := Fin r × Fin (D+1) × Fin (D+1)

/-- Total number of bits, across all copies and all three parts. -/
def size (r D : ℕ) := 3 * Fintype.card (Label r D)

/-- Label in each part of the row. -/
def coordinate (a : Row r D) : Fin 3 → Label r D :=
  ![(a.1,a.2.1),(a.1,a.2.2),(a.1,a.2.1+a.2.2)]

/-- Ordered placement of the three parts on the physical register. -/
def slot (i : Fin 3) (x : Label r D) : Fin (size r D) :=
  finProdFinEquiv (i,Fintype.equivFin _ x)

/-- Equality of sites is exactly equality of the part and label. -/
theorem slot_eq {i j : Fin 3} {x y : Label r D} :
    slot i x = slot j y ↔ i = j ∧ x = y := by
  unfold slot size
  rw [finProdFinEquiv.injective.eq_iff,Prod.mk.injEq,(Fintype.equivFin _).injective.eq_iff]

/-- The placement respects the ordering of the parts. -/
theorem slot_lt {i j : Fin 3} (h : i < j) (x y : Label r D) :
    slot i x < slot j y := by
  let m := Fintype.card (Label r D)
  have hx := (Fintype.equivFin _ x).isLt
  have hm := Nat.mul_le_mul_left m (show i.val + 1 ≤ j.val from h)
  rw [Nat.mul_succ] at hm
  change (Fintype.equivFin _ x).val + m * i.val <
    (Fintype.equivFin _ y).val + m * j.val
  omega

/-- The three-site equation associated with a row of the addition table. -/
def triple (a : Row r D) : Triple (size r D) :=
  ⟨(slot 0 (coordinate a 0),slot 1 (coordinate a 1),slot 2 (coordinate a 2)),
    slot_lt (by decide) _ _,slot_lt (by decide) _ _⟩

/-- Every site is specified by a part index. -/
theorem member (a : Row r D) (z : Fin (size r D)) :
    z ∈ (triple a).sites ↔ ∃ i, z = slot i (coordinate a i) := by
  rw [Triple.mem_sites]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

/-- The physical triple system used to test finite-degree guarantees. -/
def system (r D : ℕ) : Finset (Triple (size r D)) :=
  Finset.univ.image triple

end Qatlib.Papers.QAOABddOcc14.MainResults.Latin
