/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Leading

@[expose] public section

/-!
# Explicit, uniform bounds for the two continuous peak formulas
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

/-- Error in the leading approximation on actual normalized states.
The marked mean controls when the linear order of (4.16) is valid. -/
theorem p16 (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) ≤ 1/2) (hs : 0 < sin (β/2)) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let x := k η a
    let y := l η a
    let P := peak R w (z₁ β β w x y) (z₂ β β w x y)
    |P - rhs16 R β w x y| ≤ 3*(3*w + sqrt w * ‖scale w x‖) := by
  intro w R x y P
  have hv : ‖transfer β w x y‖ ≤ 1 := transfer_bound η a hη ha hw (by linarith) hs
  have hl : ‖scale (1-w) y‖ ≤ 1 := (scaled_means η a hη ha).2
  have hy : ‖phase (-(β/2))*y‖ ≤ 2 := by
    rw [norm_mul,phase_norm,one_mul]
    exact unmarked_bound hu y hl
  rw [show P = _ from exact_peak hw (by linarith) hs x y R, expression16,add_sub_add_left_eq_sub]
  exact (stable _ _ _).trans (mul_le_mul (by linarith only [hv,hy])
    (unweighted hw hu hs x y hv hl) (norm_nonneg _) (by norm_num))

/-- The leading term of (4.17) has a uniform error bound at every
interior weight, with no hypothesis on the initial marked mean. -/
theorem p17 (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hs : 0 < sin (β/2)) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let x := k η a
    let y := l η a
    let P := peak R w (z₁ β β w x y) (z₂ β β w x y)
    |P - rhs17 R β w x y| ≤ 2*(2*w + sqrt w * ‖scale w x‖) := by
  intro w R x y P
  have hv : ‖transfer β w x y‖ ≤ 1 := transfer_bound η a hη ha hw hu hs
  have hl : ‖scale (1-w) y‖ ≤ 1 := (scaled_means η a hη ha).2
  have hy : ‖lead β w y‖ ≤ 1 := by rw [lead,norm_mul,phase_norm,one_mul];exact hl
  rw [show P = _ from exact_peak hw hu hs x y R,rhs17,add_sub_add_left_eq_sub]
  exact (stable _ _ _).trans (mul_le_mul (by linarith only [hv,hy])
    (weighted hw hu hs x y hv hl) (norm_nonneg _) (by norm_num))

end Qatlib.Papers.RecurGrover00.MainResults.Repair
