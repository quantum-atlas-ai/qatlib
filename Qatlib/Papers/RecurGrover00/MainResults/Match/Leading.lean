/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Orders
public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Sign

@[expose] public section

/-!
# When the adjusted leading envelope reaches its upper bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Match

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

/-- Adjustment prescribed on p. 6 makes the phase of (4.17) zero. -/
theorem adjustment (x y : ℂ) :
    relative (pi-2*(x.arg-y.arg)) x y = 0 := by
  unfold relative
  ring

/-- At alignment, or with a vanishing mean, the displayed order-zero
formula reaches the total initial energy in the mean plane. -/
theorem leading (hw : 0 ≤ w) (hu : w ≤ 1) (x y : ℂ)
    (h : relative β x y = 0 ∨ x = 0 ∨ y = 0) :
    score (scale w x) (lead β w y) = energy w x y := by
  rw [score_eq,scale_norm,lead_norm,mul_pow,mul_pow,Real.sq_sqrt hw,
    Real.sq_sqrt (sub_nonneg.mpr hu), angle_term hw hu]
  have ht : ‖((1-w:ℝ):ℂ)*(‖y‖:ℂ)^2 * phase (relative β x y) + w * (‖x‖:ℂ)^2‖ =
      (1-w)*‖y‖^2 + w*‖x‖^2 := by
    rcases h with h | h | h
    · rw [h,show phase 0 = 1 by simp [phase],mul_one,← Complex.ofReal_pow,
        ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,
        Complex.norm_real,Real.norm_of_nonneg]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _))
        (mul_nonneg hw (sq_nonneg _))
    · rw [h,norm_zero]
      simp only [Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
        norm_mul,phase_norm,mul_one,norm_pow,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hu),Real.norm_of_nonneg (norm_nonneg _)]
    · rw [h,norm_zero]
      simp [norm_pow,Complex.norm_real,Real.norm_of_nonneg hw]
  rw [ht,energy]
  ring

/-- This is the ceiling 1−Wₗσₗ² on actual normalized data, with the
variance interpreted as residual mass if the reference has zeros. -/
theorem leading_ceiling {M L : Type} [Fintype M] [Fintype L]
    (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (h : relative β (k η a) (l η a) = 0 ∨ k η a = 0 ∨ l η a = 0) :
    rhs17 (mass (residual (good η) (good a))) β (mass (good η)) (k η a) (l η a) =
      1 - mass (residual (bad η) (bad a)) := by
  have hu : mass (good η) ≤ 1 := by linarith [total η hη,Component.nonneg (bad η)]
  rw [rhs17, leading (Component.nonneg _) hu _ _ h]
  linarith only [total_energy η a hη ha]

end Qatlib.Papers.RecurGrover00.MainResults.Match
