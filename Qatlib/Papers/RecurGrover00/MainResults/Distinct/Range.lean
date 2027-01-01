/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Distinct.Gain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The fixed-angle conclusion and a quantitative shrinking-gap regime
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Distinct

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β γ w : ℝ}
variable {M L : Type} [Fintype M] [Fintype L]

/-- The constants here are fixed before the search space, unitary, initial
state and observation time. This is the uniform order in §IV.A. -/
theorem fixed (hb : 0 < β) (hb' : β < 2*pi) (hg : 0 < γ) (hg' : γ < 2*pi)
    (hne : β ≠ γ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (η a : QState (StateIndex I J)), Normalized η → Normalized a →
        mass (good η) ≤ ε → ∀ t : ℕ,
        |generalizedSuccess β γ η a t - mass (good a)| ≤ C*sqrt (mass (good η)) := by
  have hs := (positive hb hb' hg hg' hne).2.2
  refine ⟨48/sin (offset β γ),sin (offset β γ)^2/8,by positivity,by positivity,?_⟩
  intro I J _ _ _ _ η a hη ha hw t
  rw [readout]
  exact change_bound η a hη ha hs (by linarith) t

/-- Close to the nonwrapped diagonal the condition on w is quadratic
in the separation, as in the last paragraph of §IV.A. -/
theorem shrinking (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hne : β ≠ γ) (hgap : |β-γ| ≤ pi) (hw : 8*mass (good η) ≤ (|β-γ|/pi)^2) (t : ℕ) :
    |success β γ η a t - mass (good a)| * |β-γ| ≤ 48*pi * sqrt (mass (good η)) := by
  have he : 0 < |β-γ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hl : |β-γ|/pi ≤ sin (offset β γ) := by
    have h := Real.mul_le_sin (half_pos he).le (by linarith)
    rw [offset]
    convert h using 1
    ring
  have hs := (div_pos he Real.pi_pos).trans_le hl
  have hh := hw.trans (pow_le_pow_left₀ (div_pos he Real.pi_pos).le hl 2)
  have hz := change_bound η a hη ha hs hh t
  rw [div_mul_eq_mul_div,le_div_iff₀ hs] at hz
  have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ Real.pi_pos).mp hl)
    (abs_nonneg (success β γ η a t - mass (good a)))
  linarith only [hm,mul_le_mul_of_nonneg_right hz Real.pi_pos.le]

end Qatlib.Papers.RecurGrover00.MainResults.Distinct
