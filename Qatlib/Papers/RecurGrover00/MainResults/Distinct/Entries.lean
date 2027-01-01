/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Distinct.Roots

@[expose] public section

/-!
# Entries and both orderings in Eqs. (4.5)–(4.10)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Distinct

open Word Modes
open Real (pi sqrt sin cos)
variable {β γ w : ℝ}

/-- The marked diagonal and off-diagonal entries have uniform linear
remainders at arbitrary phases. -/
theorem entries (β γ : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) :
    ‖aa β γ w + phase γ‖ ≤ 2*w ∧
    ‖bb β w - (1-phase β)‖ ≤ 2*w ∧ ‖bb β w‖ ≤ 2 := by
  have hh : ‖1-phase β‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,phase_norm];norm_num)
  have hc := mul_le_mul_of_nonneg_right hh hw
  constructor
  · rw [aa, sub_add_cancel,norm_mul,norm_mul,phase_norm,mul_one,
      Complex.norm_real,Real.norm_of_nonneg hw]
    exact hc
  constructor
  · rw [show bb β w - (1-phase β) = -((1-phase β)*w) by unfold bb;ring,
      norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
    exact hc
  · rw [bb,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    simpa using mul_le_mul hh (by linarith : 1-w ≤ 1)
      (sub_nonneg.mpr hu) (by norm_num)

/-- Equation (4.7) and (4.8) with roots identified before taking limits. -/
theorem first_order (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 < sin (offset β γ)) (h : γ < β) :
    let s := sin (offset β γ)
    ‖phase (plus β γ w) + phase β‖ * s ≤ 6*w ∧
    ‖phase (minus β γ w) + phase γ‖ * s ≤ 6*w := by
  have hx : offset β γ = (β-γ)/2 := by rw [offset,abs_of_pos (sub_pos.mpr h)]
  have hh := branch hw hu hs
  dsimp only at hh
  rw [show (β+γ)/2 + offset β γ = β by rw [hx];ring,
    show (β+γ)/2 - offset β γ = γ by rw [hx];ring] at hh
  exact hh

/-- Equations (4.9) and (4.10) have the two phase labels interchanged. -/
theorem second_order (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 < sin (offset β γ)) (h : β < γ) :
    let s := sin (offset β γ)
    ‖phase (plus β γ w) + phase γ‖ * s ≤ 6*w ∧
    ‖phase (minus β γ w) + phase β‖ * s ≤ 6*w := by
  have hx : offset β γ = (γ-β)/2 := by rw [offset,abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
  have hh := branch hw hu hs
  dsimp only at hh
  rw [show (β+γ)/2 + offset β γ = γ by rw [hx];ring,
    show (β+γ)/2 - offset β γ = β by rw [hx];ring] at hh
  exact hh

end Qatlib.Papers.RecurGrover00.MainResults.Distinct
