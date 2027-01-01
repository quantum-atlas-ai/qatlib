/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Latin.Instance
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Any two coordinates identify the full equation in the cyclic addition table
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Latin

open Incidence

variable {r D : ℕ}

/-- Knowing any two of the three sites uniquely recovers the row. -/
theorem two {i j : Fin 3} (hne : i ≠ j) {a b : Row r D}
    (hi : coordinate a i = coordinate b i) (hj : coordinate a j = coordinate b j) :
    a = b := by
  have h₁ : coordinate a 0 = coordinate b 0 →
      coordinate a 1 = coordinate b 1 → a = b := by
    intro h g
    simp [coordinate] at h g
    exact Prod.ext h.1 (Prod.ext h.2 g.2)
  have h₂ : coordinate a 0 = coordinate b 0 →
      coordinate a 2 = coordinate b 2 → a = b := by
    intro h g
    simp [coordinate] at h g
    have hs := g.2
    rw [h.2] at hs
    exact Prod.ext h.1 (Prod.ext h.2 (add_left_cancel hs))
  have h₃ : coordinate a 1 = coordinate b 1 →
      coordinate a 2 = coordinate b 2 → a = b := by
    intro h g
    simp [coordinate] at h g
    have hs := g.2
    rw [h.2] at hs
    exact Prod.ext h.1 (Prod.ext (add_right_cancel hs) h.2)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hne rfl).elim | exact h₁ hi hj | exact h₂ hi hj | exact h₃ hi hj
    | exact h₁ hj hi | exact h₂ hj hi | exact h₃ hj hi

/-- No two rows produce the same physical triple. -/
theorem triple_injective : Function.Injective (triple (r := r) (D := D)) := by
  intro a b h
  apply two (i := 0) (j := 1) (by decide)
  · exact (slot_eq.mp (congrArg Triple.first h)).2
  · exact (slot_eq.mp (congrArg Triple.second h)).2

/-- The system contains r(D+1)² distinct equations. -/
theorem count (r D : ℕ) : (system r D).card = r * (D+1)^2 := by
  rw [system,Finset.card_image_of_injective _ triple_injective]
  simp [Row, pow_two]

/-- A site belongs to a triple precisely at the matching coordinate. -/
theorem slot_mem (a : Row r D) (i : Fin 3) (v : Label r D) :
    slot i v ∈ (triple a).sites ↔ coordinate a i = v := by
  rw [member]
  simp [slot_eq,eq_comm]

/-- Distinct equations share at most one bit, even inside a copy. -/
theorem is_linear (r D : ℕ) : linear (system r D) := by
  intro p hp q hq hne x hx hx' y hy hy'
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨i,rfl⟩ := (member a x).mp hx
  obtain ⟨j,rfl⟩ := (member a y).mp hy
  have hi := (slot_mem _ _ _).mp hx'
  have hj := (slot_mem _ _ _).mp hy'
  by_cases h : i = j
  · rw [h]
  · exact (hne (congrArg triple (two h hi hj))).elim

end Qatlib.Papers.QAOABddOcc14.MainResults.Latin
