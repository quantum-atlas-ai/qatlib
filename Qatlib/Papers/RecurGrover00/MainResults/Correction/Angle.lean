/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Transfer

@[expose] public section

/-!
# The phase-matching equation at positive marked and unmarked weights
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Correction

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}
open Attainment

/-- The exact phase residual depends only on the two weighted means. -/
def error (β : ℝ) (x y : ℂ) : ℝ :=
  cos (β/2)*(‖y‖^2-dot x y) - sin (β/2)*wedge x y

/-- The balance in the transfer coordinates factors into the real phase
residual and a nonzero scale at interior weight. -/
theorem factor (hu : w < 1) (x y : ℂ) :
    tilt β w * ‖lead β w y‖^2 - stretch β w * dot (scale w x) (lead β w y) =
    sqrt w * (1-w) / radius β w * error β x y := by
  rw [tilt,stretch,projection,lead_norm,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hu.le),error]
  have he := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  simp only [div_eq_mul_inv _ (radius β w)]
  linear_combination -sqrt w * (radius β w)⁻¹ *
    (cos (β/2)*dot x y + sin (β/2)*wedge x y)*he

/-- The score attains the input energy exactly when the phase residual vanishes. -/
theorem mean_iff (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (x y : ℂ) :
    score (scale w x) (transfer β w x y) = energy w x y ↔ error β x y = 0 := by
  have hr := (sub_pos.mpr hu).trans_le (radius_bounds hw.le hu.le hs.le).1
  have hz : sqrt w * (1-w) / radius β w ≠ 0 := by positivity
  rw [criterion hw hu hs,← sub_eq_zero, factor hu,mul_eq_zero,or_iff_right hz]

/-- The exact replacement for the saturation claim on p. 6. There is no
alignment hypothesis and neither sector mean needs to be nonzero. -/
theorem peak_iff {M L : Type} [Fintype M] [Fintype L] (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hs : 0 < sin (β/2)) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let x := k η a
    let y := l η a
    peak R w (z₁ β β w x y) (z₂ β β w x y) =
      1 - mass (residual (bad η) (bad a)) ↔ error β x y = 0 := by
  intro w R x y
  have hc : 1 - mass (residual (bad η) (bad a)) = R + energy w x y := by
    have h₀ := total_energy η a hη ha
    change R + _ + energy w x y = _ at h₀
    linarith
  rw [exact_peak hw hu hs x y R,hc,add_right_inj,mean_iff hw hu hs]

end Qatlib.Papers.RecurGrover00.MainResults.Correction
