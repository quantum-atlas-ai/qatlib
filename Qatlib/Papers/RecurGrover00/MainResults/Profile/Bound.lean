/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Energy
public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Signal

@[expose] public section

/-!
# The exact envelope and its distance from the invariant ceiling
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Profile

open Qatlib.Foundations.PureStateMath
open Component Word Modes
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

/-- The initial state energy, split into two fixed residuals and the mean plane. -/
theorem total_energy (η a : QState (StateIndex M L)) (hη : Normalized η)
    (ha : Normalized a) :
    mass (residual (good η) (good a)) + mass (residual (bad η) (bad a)) +
      energy (mass (good η)) (k η a) (l η a) = 1 := by
  have he := total a ha
  rw [split (good η) (good a),split (bad η) (bad a),
    show mass (bad η) = 1 - mass (good η) by linarith [total η hη]] at he
  unfold energy k l
  linarith

/-- The real envelope differs from the invariant ceiling by a nonnegative
unmarked modal term. This is exact at arbitrary positive sector weights. -/
theorem deficit (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hβ : phase β ≠ 1) :
    let w := mass (good η)
    let u := z₁ β γ w (k η a) (l η a)
    let v := z₂ β γ w (k η a) (l η a)
    let r := (phase (plus β γ w) - aa β γ w)/bb β w
    let s := (phase (minus β γ w) - aa β γ w)/bb β w
    1 - mass (residual (bad η) (bad a)) =
      peak (mass (residual (good η) (good a))) w u v +
        (1-w)*‖r*(‖u‖:ℂ) + s*(‖v‖:ℂ)‖^2 := by
  intro w u v r s
  have hj := solution β γ η a hη hw hu hβ 0
  simp only [orbit,Function.iterate_zero_apply,pow_zero,mul_one] at hj
  have hx : k η a = u-v := hj.1
  have hy : l η a = r*u-s*v := hj.2
  have he := total_energy η a hη ha
  change _ + energy w _ _ = _ at he
  rw [hx,hy,aligned w r s u v (orthogonal β γ hw hu hβ)] at he
  unfold peak
  linarith

end Qatlib.Papers.RecurGrover00.MainResults.Profile
