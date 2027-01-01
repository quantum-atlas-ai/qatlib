/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Latin.Linear
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Every occupied site has exactly D+1 incident equations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Latin

open Incidence

variable {r D : ℕ}

/-- Complete a row with the given coordinate by specifying a free
label. In the third part the missing coordinate is obtained by subtraction. -/
def complete (i : Fin 3) (v : Label r D) (u : Fin (D+1)) : Row r D :=
  if i = 0 then (v.1,v.2,u) else
  if i = 1 then (v.1,u,v.2) else (v.1,u,v.2-u)

/-- Recover the free label in this row parameterization. -/
def free (i : Fin 3) (a : Row r D) : Fin (D+1) :=
  if i = 0 then a.2.2 else a.2.1

/-- Completion fills the selected slot. -/
theorem coordinate_complete (i : Fin 3) (v : Label r D) (u : Fin (D+1)) :
    coordinate (complete i v u) i = v := by
  fin_cases i <;> simp [coordinate,complete]

/-- Distinct values of the free label give distinct rows. -/
theorem complete_injective (i : Fin 3) (v : Label r D) :
    Function.Injective (complete i v) := by
  refine Function.LeftInverse.injective (g := free i) ?_
  intro u
  fin_cases i <;> simp [free,complete]

/-- Every incident equation arises from a value of the free label. -/
theorem complete_free (i : Fin 3) (a : Row r D) :
    complete i (coordinate a i) (free i a) = a := by
  fin_cases i <;> simp [free,coordinate,complete]

/-- Exactly D+1 marked equations pass through each label of each copy. -/
theorem through_count (i : Fin 3) (v : Label r D) :
    (through (system r D) (slot i v)).card = D+1 := by
  have hs : through (system r D) (slot i v) = Finset.univ.image (triple ∘ complete i v) := by
    ext p
    constructor
    · intro hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h₁
      obtain rfl := (slot_mem _ _ _).mp h₂
      exact Finset.mem_image.mpr ⟨free i a,Finset.mem_univ _,by
        rw [Function.comp_apply,complete_free]⟩
    · intro hp
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨complete i v u,Finset.mem_univ _,rfl⟩,
          (slot_mem _ _ _).mpr (coordinate_complete _ _ _)⟩
  rw [hs,Finset.card_image_of_injective _ (triple_injective.comp (complete_injective i v)),
    Finset.card_univ,Fintype.card_fin]

/-- Regularity holds for arbitrarily many copies. -/
theorem is_regular (r D : ℕ) : regular (system r D) D := by
  intro p hp z hz
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨i,rfl⟩ := (member a z).mp hz
  exact through_count _ _

end Qatlib.Papers.QAOABddOcc14.MainResults.Latin
