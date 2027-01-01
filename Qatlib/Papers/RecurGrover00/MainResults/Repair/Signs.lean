/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Sign
public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Leading

@[expose] public section

/-!
# Both leading coefficients and the sign in Eq. (4.15)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Repair

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

/-- The indicated sign chooses the marked part in the printed leading expression. -/
def mode (β w : ℝ) (x y : ℂ) (sign : ℂ) : ℂ :=
  (printed β y + sign * scale w x) / (2*sqrt w)

/-- The corrected leading term changes the sign of the unmarked part only. -/
def corrected (β w : ℝ) (x y : ℂ) (sign : ℂ) : ℂ :=
  (phase (-(β/2))*y + sign * scale w x) / (2*sqrt w)

private theorem cancel (hw : 0 < w) (x a u v : ℂ)
    (he : 2*scale w a = u+x) :
    2*sqrt w * ‖a-(v+x)/(2*sqrt w)‖ = ‖u-v‖ := by
  let c : ℂ := 2 * sqrt w
  have hn : c ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast (Real.sqrt_pos.mpr hw).ne')
  have hh : ‖c‖ = 2*sqrt w := by
    rw [show c = 2 * (sqrt w:ℂ) from rfl,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hh,← norm_mul,mul_sub,mul_div_cancel₀ _ hn]
  unfold scale at he
  rw [show c * a = u+x by rw [show c = 2*(sqrt w:ℂ) from rfl,mul_assoc,he]]
  rw [add_sub_add_right_eq_sub]

/-- Both printed signs have the same error in norm after the real scaling.
The common transfer component is the source of any defect. -/
theorem mode_errors (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (x y : ℂ) :
    (2*sqrt w * ‖z₁ β β w x y - mode β w x y 1‖ = ‖transfer β w x y - printed β y‖) ∧
    (2*sqrt w * ‖z₂ β β w x y - mode β w x y (-1)‖ = ‖transfer β w x y - printed β y‖) := by
  obtain ⟨h₁,h₂⟩ := recover_both hw hu hs x y
  rw [mode,mode,one_mul,neg_one_mul]
  exact ⟨cancel hw _ _ _ _ h₁, cancel hw _ _ _ _ (by rwa [← sub_eq_add_neg])⟩

/-- With the corrected phase both coefficient errors are uniformly bounded
on normalized inputs, as required by the O(1) scale in (4.15). -/
theorem repaired (hw : 0 < w) (hu : w ≤ 1/2) (hs : 0 < sin (β/2))
    (x y : ℂ) (hv : ‖transfer β w x y‖ ≤ 1) (hl : ‖scale (1-w) y‖ ≤ 1)
    (hx : ‖scale w x‖ ≤ 1) :
    ‖z₁ β β w x y - corrected β w x y 1‖ ≤ 2 ∧
    ‖z₂ β β w x y - corrected β w x y (-1)‖ ≤ 2 := by
  have he : w ≤ sqrt w := by nlinarith [Real.sq_sqrt hw.le,Real.sqrt_nonneg w]
  have hr : ‖transfer β w x y - phase (-(β/2))*y‖ ≤ 2*sqrt w*2 := by
    apply (unweighted hw hu hs x y hv hl).trans
    linarith only [he,mul_le_of_le_one_right (Real.sqrt_nonneg w) hx]
  obtain ⟨h₁,h₂⟩ := recover_both hw (by linarith) hs x y
  rw [corrected,corrected,one_mul,neg_one_mul]
  rw [sub_eq_add_neg] at h₂
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*sqrt w)
    rwa [cancel hw _ _ _ _ h₁]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*sqrt w)
    rwa [cancel hw _ _ _ _ h₂]

end Qatlib.Papers.RecurGrover00.MainResults.Repair
