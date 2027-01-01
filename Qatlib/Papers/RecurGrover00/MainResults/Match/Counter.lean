/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Match.Ceiling

@[expose] public section

/-!
# A nonzero gap to the ceiling despite a vanishing marked mean
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Match

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

/-- The fully supported two-address reference with one unmarked basis input has
zero marked mean. The predicted leading peak is one, whereas the true
envelope, even allowing real times, is strictly smaller. -/
theorem strict (hw : 0 < w) (hu : w < 1) :
    let η := Example.reference w
    let x := k η outside
    let y := l η outside
    let R := mass (residual (good η) (good outside))
    let P := peak R w (z₁ (pi/2) (pi/2) w x y) (z₂ (pi/2) (pi/2) w x y)
    Normalized η ∧ Normalized outside ∧ x = 0 ∧
      rhs17 R (pi/2) w x y = 1 ∧ P = (1-w)/(1-w/2) ∧ P < 1 := by
  intro η x y R P
  obtain ⟨hx,hr,hy,hs⟩ := outside_data hw hu
  have hη := Example.normalized_ref hw.le hu.le
  have hl := leading_ceiling (β := pi/2) η outside hη outside_normalized (Or.inr (Or.inl hx))
  rw [hs,sub_zero,Example.weight hw.le] at hl
  have hd : 0 < 1-w/2 := by linarith
  have he := empty_marked hw hu Example.angle y
  rw [Example.radius_exact hw.le hu.le] at he
  have hp : P = (1-w)/(1-w/2) := by
    change x = 0 at hx
    change R = 0 at hr
    change (1-w)*‖y‖^2 = 1 at hy
    unfold P
    rw [exact_peak hw hu Example.angle,hx,hr,zero_add,eq_div_iff hd.ne',mul_comm,he]
    linear_combination (1-w)*hy
  exact ⟨hη,outside_normalized,hx,hl,hp,by rw [hp,div_lt_one hd];linarith⟩

end Qatlib.Papers.RecurGrover00.MainResults.Match
