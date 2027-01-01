/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Distinct.Physical

@[expose] public section

/-!
# Uniform gain at unequal angles, independently of the number of iterations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Distinct

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β γ w : ℝ}
variable {M L : Type} [Fintype M] [Fintype L]

/-- Equation (4.11) on the actual orbit, scaled to expose all gap dependence. -/
theorem contrast (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hβ : phase β ≠ 1) (hs : 0 < sin (offset β γ))
    (hg : 8*mass (good η) ≤ sin (offset β γ)^2) :
    let w := mass (good η)
    let u := z₁ β γ w (k η a) (l η a)
    let v := z₂ β γ w (k η a) (l η a)
    swing w u v * sin (offset β γ) ≤ 24 * sqrt w := by
  intro w u v
  have hu : w < 1 := by unfold w;nlinarith [Real.sin_sq_add_cos_sq (offset β γ)]
  obtain ⟨hu₁,hu₂⟩ := scale_bound β γ η a hη ha hw hu hβ
  obtain ⟨hv₁,hv₂⟩ := coefficients η a hη ha hw hs hg
  have hne : β ≠ γ := by intro h; simp [offset,h] at hs
  have he : swing w u v = 2 * sqrt w * (sqrt w * ‖u‖) * ‖v‖ := by
    unfold swing
    linear_combination -(2*‖u‖*‖v‖) * Real.sq_sqrt hw.le
  rw [he]
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : ‖v‖ * sin (offset β γ) ≤ 12 := hv₂ h
    have hx := mul_le_mul hu₁ hh (mul_nonneg (norm_nonneg _) hs.le) zero_le_one
    change sqrt w * ‖u‖ * (‖v‖*sin (offset β γ)) ≤ _ at hx
    linarith only [mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg w)]
  · have hh : ‖u‖ * sin (offset β γ) ≤ 12 := hv₁ h
    have hx := mul_le_mul hu₂ hh (mul_nonneg (norm_nonneg _) hs.le) zero_le_one
    change sqrt w * ‖v‖ * (‖u‖*sin (offset β γ)) ≤ _ at hx
    linarith only [mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg w)]

/-- The change in measured success at any natural time satisfies the same
uniform square-root rate, including zero weight and a trivial rotation. -/
theorem change_bound (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hs : 0 < sin (offset β γ)) (hg : 8*mass (good η) ≤ sin (offset β γ)^2) (t : ℕ) :
    |success β γ η a t - mass (good a)| ≤
      (48 / sin (offset β γ)) * sqrt (mass (good η)) := by
  by_cases hβ : phase β = 1
  · rw [no_mixing hβ,sub_self,abs_zero];positivity
  rcases (Component.nonneg (good η)).eq_or_lt with h|hw
  · rw [zero_marked β γ η a h.symm,sub_self,abs_zero];positivity
  have hu : mass (good η) < 1 := by nlinarith [Real.sin_sq_add_cos_sq (offset β γ)]
  let w := mass (good η)
  let R := mass (residual (good η) (good a))
  let u := z₁ β γ w (k η a) (l η a)
  let v := z₂ β γ w (k η a) (l η a)
  have hh : 2*swing w u v ≤ 48/sin (offset β γ)*sqrt w := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    linarith only [show swing w u v * sin (offset β γ) ≤ 24*sqrt w from
      contrast η a hη ha hw hβ hs hg]
  have h₀ : success β γ η a 0 = mass (good a) := by rw [success,Component.marked];rfl
  rw [← h₀,signal β γ η a hη hw hu hβ t,signal β γ η a hη hw hu hβ 0]
  refine le_trans ?_ hh
  have hn : 0 ≤ swing w u v := by unfold swing;positivity
  change |value R w u v _ _ - value R w u v _ _| ≤ _
  unfold value
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_nonneg hn,mul_comm 2 (swing w u v)]
  apply mul_le_mul_of_nonneg_left _ hn
  apply (abs_sub _ _).trans
  exact le_trans (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)) (by norm_num)

end Qatlib.Papers.RecurGrover00.MainResults.Distinct
