/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Distinct.Entries
public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Leading

@[expose] public section

/-!
# Small coefficients without any uniform bound on the initial marked mean
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Distinct

open Word Modes
open Real (pi sqrt sin cos)
variable {β γ w : ℝ}

/-- If a root is close to the marked phase, its contribution to the numerator
is small enough to cancel the possible inverse-square-root growth of x. -/
theorem numerator (hw : 0 < w) (hu : w ≤ 1/2) (hs : 0 < sin (offset β γ))
    (hg : 8*w ≤ sin (offset β γ)^2) (x r : ℂ) (hx : sqrt w * ‖x‖ ≤ 1)
    (hr : ‖r + phase γ‖ * sin (offset β γ) ≤ 6*w) :
    ‖(r-aa β γ w)*x‖ ≤ 8 := by
  let s := sin (offset β γ)
  have ht : sqrt w ≤ s := (Real.sqrt_le_iff).mpr ⟨hs.le,by unfold s;linarith⟩
  have hb := (entries β γ hw.le (by linarith)).1
  have hn : ‖r-aa β γ w‖ * s ≤ 8*w := by
    rw [show r - aa β γ w = (r+phase γ) - (aa β γ w+phase γ) by ring]
    apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hs.le).trans
    have h : ‖aa β γ w+phase γ‖ * s ≤ 2*w :=
      (mul_le_of_le_one_right (norm_nonneg _) (Real.sin_le_one _)).trans hb
    linarith
  have hv : ‖r-aa β γ w‖ ≤ 8*sqrt w := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hw)
    have hl := mul_le_mul_of_nonneg_left ht (norm_nonneg (r-aa β γ w))
    linarith only [hl,hn,Real.sq_sqrt hw.le]
  rw [norm_mul]
  linarith only [hx,mul_le_mul_of_nonneg_right hv (norm_nonneg x)]

/-- The small coefficient is at most 12 divided by the limiting sine.
The estimate is valid for all normalized input-sector means. -/
theorem small (hw : 0 < w) (hu : w ≤ 1/2) (hs : 0 < sin (offset β γ))
    (hg : 8*w ≤ sin (offset β γ)^2) (x y r : ℂ) (hx : sqrt w * ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 2) (hr : ‖r + phase γ‖ * sin (offset β γ) ≤ 6*w) :
    ‖coefficient (aa β γ w) (bb β w) (phase (plus β γ w)) (phase (minus β γ w))
      x y r‖ * sin (offset β γ) ≤ 12 := by
  have hd := (gap_control hw.le (by linarith) hs hg).2
  rw [coefficient,norm_div]
  apply (mul_le_mul_of_nonneg_left hd (by positivity)).trans
  rw [div_mul_cancel₀ _ (hs.trans_le hd).ne']
  apply (norm_sub_le _ _).trans
  have hb := (entries β γ hw.le (by linarith)).2.2
  rw [norm_mul (bb β w)]
  linarith only [numerator hw hu hs hg x r hx hr,
    mul_le_mul hb hy (norm_nonneg _) (by norm_num)]

end Qatlib.Papers.RecurGrover00.MainResults.Distinct
