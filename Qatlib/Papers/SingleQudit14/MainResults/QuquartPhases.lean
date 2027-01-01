/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQudit14.MainResults.RelabelledFourier
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The phases of all eight ququart examples

In Equations (4)–(6) of arXiv:1403.5861v3, `U₁` through `U₄` translate
by `0,1,2,3`. In the same zero-based convention `U₅` through `U₈`
reflect about `3,2,1,0`. Tracking the phases checks that the oracle is
applied in the forward direction, even though the phases disappear in
the final measurement.
-/

set_option autoImplicit false

namespace Qatlib.Papers.SingleQudit14.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped Matrix

private theorem character_four_one : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 4) (1 : ℤ)
  norm_num at h
  exact h.trans ((congrArg Complex.exp (by ring :
    (2 : ℂ) * Real.pi * Complex.I / 4 = Real.pi / 2 * Complex.I)).trans
      Complex.exp_pi_div_two_mul_I)

/-- The standard character on four labels takes values `1,i,-1,-i` in that order. -/
theorem character_four (a : ZMod 4) :
    ZMod.stdAddChar a =
      if a = 0 then 1 else if a = 1 then Complex.I else if a = 2 then -1 else -Complex.I := by
  have h2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
    rw [show (2 : ZMod 4) = 1 + 1 by decide, ZMod.stdAddChar.map_add_eq_mul,
      character_four_one, Complex.I_mul_I]
  have h3 : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
    rw [show (3 : ZMod 4) = 2 + 1 by decide, ZMod.stdAddChar.map_add_eq_mul,
      h2, character_four_one, neg_one_mul]
  rcases (show ∀ b : ZMod 4, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by decide) a with h | h | h | h
  · subst a
    simp
  · subst a
    rw [character_four_one, ite_eq_right (by decide), ite_eq_left rfl]
  · subst a
    rw [h2]
    simp only [↓reduceIte, ite_eq_right (by decide : (2 : ZMod 4) ≠ 0),
      ite_eq_right (by decide : (2 : ZMod 4) ≠ 1)]
  · subst a
    rw [h3]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- The four output vectors of Equation (5), in the printed order. -/
theorem four_translation_phases :
    let out (a : ZMod 4) := Run (permMatrix (rotPerm a)) (orientationCircuit 4) (Ket 1)
    let e := Ket (1 : ZMod 4)
    out 0 = e ∧ out 1 = (-Complex.I) • e ∧ out 2 = -e ∧ out 3 = Complex.I • e := by
  dsimp only
  simp only [run_rotation, mul_one, neg_zero, show -(1 : ZMod 4) = 3 by decide,
    show -(2 : ZMod 4) = 2 by decide, show -(3 : ZMod 4) = 1 by decide]
  simp [character_four, show (1 : ZMod 4) ≠ 0 by decide,
    show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 2 by decide]

/-- The four output vectors of Equation (6), in the printed order. -/
theorem four_reflection_phases :
    let out (a : ZMod 4) := Run (permMatrix (reflPerm a)) (orientationCircuit 4) (Ket 1)
    let e := Ket (-1 : ZMod 4)
    out 3 = (-Complex.I) • e ∧ out 2 = -e ∧ out 1 = Complex.I • e ∧ out 0 = e := by
  dsimp only
  simp only [run_reflection, mul_one]
  simp [character_four, show (1 : ZMod 4) ≠ 0 by decide,
    show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 2 by decide]

end Qatlib.Papers.SingleQudit14.MainResults
