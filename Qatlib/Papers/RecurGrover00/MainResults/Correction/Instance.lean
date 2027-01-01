/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Attainment.Input
public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Choice

@[expose] public section

/-!
# A normalized full-support family on the exceptional line
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Correction

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- Both means have the same real part. -/
def scaleFactor (w : ℝ) : ℝ := 1 / sqrt (1+w)

/-- The marked component has an additional imaginary part. -/
def input (w : ℝ) : QState Example.Register :=
  Sum.elim (fun _ => sqrt w * ((1+Complex.I)*scaleFactor w))
    (fun _ => sqrt (1-w)*(scaleFactor w:ℂ))

/-- This physical input is normalized at every admissible weight. -/
theorem normalized (hw : 0 < w) (hu : w < 1) : Normalized (input w) := by
  have h₀ : ‖1+Complex.I‖^2 = 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp
    norm_num
  have hs : scaleFactor w ^ 2 = 1/(1+w) := by
    rw [scaleFactor,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+w),one_pow]
  rw [Normalized,Fintype.sum_sum_type]
  simp only [input,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hw.le,
    Real.sq_sqrt (sub_nonneg.mpr hu.le),h₀,hs]
  field_simp
  ring

/-- The exceptional line is realized by a pair of actual means with a
strictly negative imaginary projection. -/
theorem singular (hw : 0 < w) (hu : w < 1) :
    let η := Example.reference w
    let a := input w
    let x := k η a
    let y := l η a
    difference x y = 0 ∧ wedge x y < 0 := by
  intro η a x y
  have hx : x = (1+Complex.I)*(scaleFactor w:ℂ) := Attainment.one_mean hw _
  have hy : y = (scaleFactor w:ℂ) := Attainment.one_mean (sub_pos.mpr hu) _
  rw [hx,hy,difference,dot,wedge]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
    Complex.I_im,Complex.one_re,Complex.one_im]
  constructor
  · ring
  · have hp : 0 < scaleFactor w := by unfold scaleFactor; positivity
    nlinarith [sq_pos_of_pos hp]

end Qatlib.Papers.RecurGrover00.MainResults.Correction
