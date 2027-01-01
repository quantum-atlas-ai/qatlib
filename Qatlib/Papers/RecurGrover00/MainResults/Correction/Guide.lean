/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Choice
public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Canonical

@[expose] public section

/-!
# Which matched rotations can realize the variance ceiling
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Correction

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

variable {M L : Type} [Fintype M] [Fintype L]

/-- Complete classification of the matched rotations with a saturated
continuous envelope. This concerns a reference of positive weight in
each sector, with no assumption of nonzero means. -/
theorem solutions (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1)
    (hb : 0 < β) (hb' : β < 2*pi) :
    let x := k η a
    let y := l η a
    Pair.envelope β β η a = 1 - mass (residual (bad η) (bad a)) ↔
      if difference x y = 0 then wedge x y = 0 else β = choice x y := by
  intro x y
  have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos hb) (by linarith)
  rw [Pair.envelope,ite_eq_left ⟨hw,hu,Equal.nontrivial hs⟩]
  refine (peak_iff η a hη ha hw hu hs).trans ?_
  split
  next hd => exact exceptional x y hd hs
  next hd => exact unique x y hd hb hb'

/-- The new explicit candidate attains the target whenever attainment is
possible. Otherwise no interior common rotation attains that target. -/
theorem feasible (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) :
    let x := k η a
    let y := l η a
    let target := 1 - mass (residual (bad η) (bad a))
    let b := choice x y
    (Pair.envelope b b η a = target ↔ difference x y ≠ 0 ∨ wedge x y = 0) ∧
      ((∃ θ : ℝ, 0 < θ ∧ θ < 2*pi ∧ Pair.envelope θ θ η a = target) ↔
        Pair.envelope b b η a = target) := by
  intro x y target b
  obtain ⟨hb,hb'⟩ := range x y
  have ht := solutions η a hη ha hw hu hb hb'
  have he : Pair.envelope b b η a = target ↔ difference x y ≠ 0 ∨ wedge x y = 0 := by
    refine ht.trans ?_
    by_cases hd : difference x y = 0 <;> simp [hd,x,y]
  refine ⟨he,?_,fun h => ⟨b,hb,hb',h⟩⟩
  rintro ⟨θ,hθ,hθ',h⟩
  apply he.mpr
  by_cases hd : difference x y = 0
  · right
    have hh := (solutions η a hη ha hw hu hθ hθ').mp h
    rw [ite_eq_left hd] at hh
    exact hh
  · exact Or.inl hd

end Qatlib.Papers.RecurGrover00.MainResults.Correction
