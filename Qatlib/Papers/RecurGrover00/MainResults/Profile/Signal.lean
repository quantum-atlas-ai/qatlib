/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Formula
public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Still

@[expose] public section

/-!
# The measured signal and independence of higher moments
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Profile

open Qatlib.Foundations.PureStateMath
open Component Word Modes
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

/-- Measured form of Eqs. (3.53)–(3.56), without any assumption on the
modal coefficients, their phases or the time dependence of the probability. -/
theorem signal (β γ : ℝ) (η a : QState (StateIndex M L)) (hη : Normalized η)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hβ : phase β ≠ 1) (t : ℕ) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let u := z₁ β γ w (k η a) (l η a)
    let v := z₂ β γ w (k η a) (l η a)
    success β γ η a t = value R w u v (ω β γ w) t := by
  intro w R u v
  rw [probability,← expansion]
  change _ + _ * ‖k η (orbit β γ η a t)‖^2 = _
  rw [(solution β γ η a hη hw hu hβ t).1]

/-- Only two initial means and the marked residual mass are required to
predict every later readout, including zero weights and repeated roots. -/
theorem determined [DecidableEq M] [DecidableEq L] (β γ : ℝ)
    (η a b : QState (StateIndex M L)) (hη : Normalized η)
    (ha : Normalized a) (hb : Normalized b) (t : ℕ)
    (hx : k η a = k η b) (hy : l η a = l η b)
    (hr : mass (residual (good η) (good a)) = mass (residual (good η) (good b))) :
    success β γ η a t = success β γ η b t := by
  have he : mass (good a) = mass (good b) := by
    rw [split (good η) (good a),split (good η) (good b),hr]
    unfold k at hx
    rw [hx]
  by_cases h : phase β = 1
  · rw [no_mixing h,no_mixing h,he]
  rcases (Component.nonneg (good η)).eq_or_lt with h₀|hw
  · rw [zero_marked β γ η a h₀.symm,zero_marked β γ η b h₀.symm,he]
  rcases (Component.nonneg (bad η)).eq_or_lt with h₁|hl
  · rw [zero_unmarked β γ η a hη ha h₁.symm,zero_unmarked β γ η b hη hb h₁.symm,he]
  have hu : mass (good η) < 1 := by linarith [total η hη]
  rw [signal β γ η a hη hw hu h,signal β γ η b hη hw hu h,hx,hy,hr]

end Qatlib.Papers.RecurGrover00.MainResults.Profile
