/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Phase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform probability envelopes around a reference window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}

/-- Numeric conditions for an affine upper bound on the probability
of continuing. The center is the maximum possible unrounded width. -/
def Fit (a c b e g j : ℝ) :=
  1 ≤ a ∧ Flag (1.2*a) j ∧ 0 ≤ g ∧ 0.5-c ≤ g ∧
    c ≤ b ∧ 0.5 ≤ b ∧ 0.041*j ≤ e ∧ g+j/2 ≤ a*(e-0.041*j)

variable {b c e g j : ℝ}

private theorem shrink {s X : ℝ}
    (hf : Fit a c b e g j) (hs : 0 ≤ s) (ha : a ≤ x)
    (hx : x = a*r) (hu : x ≤ X) (hX : X = 1.2*a)
    (hy : x ≤ y) (hr : y ≤ x+s) :
    4*X*(c-1/2) + 2*(X-x) + j*(2*s+0.164*y*s) ≤
      4*y*(c-1/2+b*(1.2-r)+e*s) := by
  obtain ⟨h₁,_,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hf
  have hl : 0 ≤ b := by linarith
  have ht : 0 ≤ 1.2-r := by
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < a)
    linarith only [hX,hx,hu]
  have hv : a ≤ y := ha.trans hy
  have hw : g+j/2 ≤ y*(e-0.041*j) :=
    h₈.trans (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h₇))
  have hd : X-x = a*(1.2-r) := by rw [hX,hx];ring
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv ht) hl
  rw [show 4*X*(c-1/2) = 4*(X-x)*(c-1/2) + 4*x*(c-1/2) by ring]
  have hc := mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr hu)
  have hy' := mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr hy)
  rw [← hd] at hb
  linarith only [hc,hy',mul_le_mul_of_nonneg_left (show y-x ≤ s by linarith) h₃,
    hb,mul_le_mul_of_nonneg_right hw hs]

/-- A bound proved from the sine of a single reference phase holds
over the entire crossing interval, with explicit rounding losses. -/
theorem affine (hs : scale p ≤ 0.41) (hl : 1 ≤ r) (hu : r ≤ 1.2)
    (hf : Fit a c b e g j) (hc : sin (2*(1.2*a)) ≤ 4*(1.2*a)*(c-1/2)) :
    miss p (a*r) ≤ c+b*(1.2-r)+e*scale p := by
  have ha : 0 < a := by linarith [hf.1]
  have hx : a ≤ a*r := by linarith only [mul_le_mul_of_nonneg_left hl ha.le]
  have ht : a*r ≤ 1.2*a := by linarith only [mul_le_mul_of_nonneg_left hu ha.le]
  have hp : 0 < a*r := ha.trans_le hx
  have hy := bounds p hp
  have hh := shrink hf (scale_pos p).le hx rfl ht rfl hy.1 hy.2.le
  have he := phase_bound hs (hf.1.trans hx) ht hf.2.1
  have hz : 0 < 4*rounded p (a*r) := by linarith [hy.1]
  rw [miss,add_comm,← le_sub_iff_add_le,div_le_iff₀ hz]
  linarith only [hc,he,hh]

/-- The sine bound also gives a stage-specific upper bound that is
independent of both rounding parameters. -/
theorem uniform (p : Parameters) {H : ℝ} (ha : 1 ≤ a)
    (hl : 1 ≤ r) (hh : 1 ≤ 4*a*(H-1/2)) : miss p (a*r) ≤ H := by
  have hx : a ≤ a*r := by nlinarith
  have hp : 0 < a := by linarith
  have ht : 0 ≤ H-1/2 := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*a)
    linarith
  apply le_of_mul_le_mul_left _ (by nlinarith : 0 < 4*(a*r))
  linarith only [(chance p (ha.trans hx)).2.2,hh,
    mul_le_mul_of_nonneg_right hx ht]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
