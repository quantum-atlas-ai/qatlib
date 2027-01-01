/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Estimate

@[expose] public section

/-!
# Square-root order for unrestricted inputs and the valid linear special case
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Repair

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

variable {M L : Type} [Fintype M] [Fintype L]

/-- The linear remainder needs an additional hypothesis. Without one,
both leading expressions are uniformly accurate to order √w. -/
theorem uniform (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) ≤ 1/2) (hs : 0 < sin (β/2)) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let x := k η a
    let y := l η a
    let P := peak R w (z₁ β β w x y) (z₂ β β w x y)
    |P - rhs16 R β w x y| ≤ 12*sqrt w ∧ |P - rhs17 R β w x y| ≤ 6*sqrt w := by
  intro w R x y P
  have he : w ≤ sqrt w := by
    have ht := Real.sq_sqrt hw.le
    unfold w
    nlinarith [Real.sqrt_nonneg (mass (good η))]
  have hb : sqrt w * ‖scale w x‖ ≤ sqrt w :=
    mul_le_of_le_one_right (Real.sqrt_nonneg _) (scaled_means η a hη ha).1
  exact ⟨(p16 η a hη ha hw hu hs).trans (by change 3*(3*w + sqrt w*‖scale w x‖) ≤ _; linarith only [he,hb]),
    (p17 η a hη ha hw (by linarith) hs).trans
      (by change 2*(2*w + sqrt w*‖scale w x‖) ≤ _;linarith only [he,hb])⟩

/-- If the marked mean is bounded independently of w, the printed linear
order holds. This condition is stronger than the general Appendix A bound. -/
theorem bounded (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) ≤ 1/2) (hs : 0 < sin (β/2))
    {K : ℝ} (hk : ‖k η a‖ ≤ K) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let x := k η a
    let y := l η a
    let P := peak R w (z₁ β β w x y) (z₂ β β w x y)
    |P - rhs16 R β w x y| ≤ 3*(3+K)*w ∧ |P - rhs17 R β w x y| ≤ 2*(2+K)*w := by
  intro w R x y P
  have he : sqrt w*‖scale w x‖ ≤ K*w := by
    rw [scale_norm,← mul_assoc,Real.mul_self_sqrt hw.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hk hw.le
  constructor
  · apply (p16 η a hη ha hw hu hs).trans
    change 3*(3*w + sqrt w*‖scale w x‖) ≤ _
    linarith only [he]
  · apply (p17 η a hη ha hw (by linarith) hs).trans
    change 2*(2*w + sqrt w*‖scale w x‖) ≤ _
    linarith only [he]

end Qatlib.Papers.RecurGrover00.MainResults.Repair
