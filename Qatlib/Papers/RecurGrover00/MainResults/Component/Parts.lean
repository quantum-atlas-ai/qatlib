/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Component.Prime
public import Qatlib.Papers.RecurGrover00.MainResults.Component.Advance

@[expose] public section

/-!
# Weighted averages and component probability of the physical state
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Component

open Qatlib.Foundations.PureStateMath
open Word Finset

variable {M L : Type} [Fintype M] [Fintype L]

/-- Marked coordinates of the actual amplitude vector. -/
def good (a : QState (StateIndex M L)) : QState M := fun i => a (.inl i)

/-- Unmarked coordinates of the same amplitude vector. -/
def bad (a : QState (StateIndex M L)) : QState L := fun i => a (.inr i)

/-- Marked and unmarked component weights in (3.12) and (3.13). -/
theorem weights (η : QState (StateIndex M L)) :
    mass (good η) = weightK η ∧ mass (bad η) = weightL η := by
  simp only [mass,good,bad,weightK,weightL,Complex.sq_norm,and_self]

/-- The two components account for the full norm, also at either endpoint. -/
theorem total (v : QState (StateIndex M L)) (h : Normalized v) :
    mass (good v) + mass (bad v) = 1 := by
  rw [Normalized,Fintype.sum_sum_type] at h
  exact h

/-- At a legal reference, both legacy weighted averages agree with the
support-safe overlap expressions used here. -/
theorem means (η a : QState (StateIndex M L)) :
    weightedAvgK η (weightK η) (primed (good η) (good a)) = mean (good η) (good a) ∧
    weightedAvgL η (weightL η) (primed (bad η) (bad a)) = mean (bad η) (bad a) := by
  rw [← (weights η).1, ← (weights η).2]
  exact ⟨mean_prime _ _, mean_prime _ _⟩

omit [Fintype L] in
/-- Born probability of the fixed marked set, with no normalization assumption. -/
theorem marked (a : QState (StateIndex M L)) :
    MeasureProb a (generalizedMarkedEvent M L) = mass (good a) := by
  simp [MeasureProb,generalizedMarkedEvent,mass,good,BornProb]

/-- The common forcing term in (3.16). This expression remains valid before
excluding the zero-reference coordinates. -/
def drive (β γ : ℝ) (η a : QState (StateIndex M L)) : ℂ :=
  (1 - phase β) * (phase γ * overlap (good η) (good a) + overlap (bad η) (bad a))

/-- The two parts of the physical step differ in their diagonal phase. -/
theorem components (β γ : ℝ) (η a : QState (StateIndex M L)) :
    good (groverStep β γ η a) = advance (good η) (good a) (drive β γ η a) (phase γ) ∧
    bad (groverStep β γ η a) = advance (bad η) (bad a) (drive β γ η a) 1 := by
  constructor
  · funext i
    simp only [good,bad,advance,drive,phase,overlap,recursion_marked,
      show ∀ x y : ℂ, star x * y = y * star x from fun _ _ => mul_comm _ _]
    ring
  · funext i
    simp only [good,bad,advance,drive,phase,overlap,recursion_unmarked,
      show ∀ x y : ℂ, star x * y = y * star x from fun _ _ => mul_comm _ _]
    ring

end Qatlib.Papers.RecurGrover00.MainResults.Component
