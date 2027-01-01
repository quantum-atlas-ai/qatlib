/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Distinct.Small

@[expose] public section

/-!
# The two orders of the actual coefficients in §IV.A
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Distinct

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β γ w : ℝ}
variable {M L : Type} [Fintype M] [Fintype L]

/-- The invariant ceiling directly bounds both scaled coefficients. -/
theorem scale_bound (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hβ : phase β ≠ 1) :
    let w := mass (good η)
    let u := z₁ β γ w (k η a) (l η a)
    let v := z₂ β γ w (k η a) (l η a)
    sqrt w * ‖u‖ ≤ 1 ∧ sqrt w * ‖v‖ ≤ 1 := by
  intro w u v
  have h : mass (residual (good η) (good a)) + w*(‖u‖+‖v‖)^2 ≤
      1 - mass (residual (bad η) (bad a)) := ceiling β γ η a hη ha hw hu hβ
  have ht : sqrt w * (‖u‖+‖v‖) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt hw.le]
    linarith only [h,Component.nonneg (residual (good η) (good a)),
      Component.nonneg (residual (bad η) (bad a))]
  rw [mul_add] at ht
  constructor <;> linarith only [ht,mul_nonneg (Real.sqrt_nonneg w) (norm_nonneg u),
    mul_nonneg (Real.sqrt_nonneg w) (norm_nonneg v)]

/-- The root ordering chooses which coefficient stays bounded for a
fixed nonzero separation. Both initial means come from the actual input. -/
theorem coefficients (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hs : 0 < sin (offset β γ))
    (hg : 8*mass (good η) ≤ sin (offset β γ)^2) :
    let w := mass (good η)
    let x := k η a
    let y := l η a
    let s := sin (offset β γ)
    (γ < β → ‖z₁ β γ w x y‖*s ≤ 12) ∧ (β < γ → ‖z₂ β γ w x y‖*s ≤ 12) := by
  intro w x y s
  have hu : w ≤ 1/2 := by unfold w;nlinarith [Real.sin_sq_add_cos_sq (offset β γ)]
  obtain ⟨hx,hy⟩ := Repair.scaled_means η a hη ha
  rw [scale_norm] at hx
  have hl := Repair.unmarked_bound hu y hy
  exact ⟨fun h => small hw hu hs hg x y _ hx hl (first_order hw.le (by linarith) hs h).2,
    fun h => small hw hu hs hg x y _ hx hl (second_order hw.le (by linarith) hs h).1⟩

end Qatlib.Papers.RecurGrover00.MainResults.Distinct
