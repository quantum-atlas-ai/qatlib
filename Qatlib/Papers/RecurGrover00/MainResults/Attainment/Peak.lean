/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Angle

@[expose] public section

/-!
# Exact saturation under the three alternatives after Eq. (4.17)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Attainment

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- The phase alternatives stated on p. 6 make the real projection zero. -/
theorem perpendicular (w : ℝ) (x y : ℂ)
    (h : relative β x y = 0 ∨ x = 0 ∨ y = 0) :
    Correction.dot (scale w x) (lead β w y) = 0 := by
  obtain ⟨z,hz,hx,hy⟩ := frame w x y h
  have h₀ (u v : ℂ) : Correction.dot (z*u) (z*v) = Correction.dot u v := by
    have hn : z.re*z.re + z.im*z.im = 1 := by
      rw [← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]
    simp only [Correction.dot,Complex.mul_re,Complex.mul_im]
    linear_combination (u.re*v.re+u.im*v.im)*hn
  rw [← h₀,hx,hy]
  simp [Correction.dot]

/-- Under the printed alignment alternatives, the true two-mode score
reaches the input mean energy iff the unmarked mean vanishes or the
common rotation is a phase inversion. -/
theorem energy_iff (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2))
    (x y : ℂ) (h : relative β x y = 0 ∨ x = 0 ∨ y = 0) :
    score (scale w x) (transfer β w x y) = energy w x y ↔
      cos (β/2) = 0 ∨ y = 0 := by
  have hm := (sub_pos.mpr hu).trans_le (radius_bounds hw.le hu.le hs.le).1
  rw [Correction.criterion hw hu hs,perpendicular w x y h,mul_zero,lead_norm]
  simp [tilt,div_eq_zero_iff,hm.ne',(Real.sqrt_pos.mpr hw).ne',
    (Real.sqrt_pos.mpr (sub_pos.mpr hu)).ne']

/-- The aligned real envelope reaches the exact variance ceiling precisely
for a sign inversion or a vanishing unmarked mean. -/
theorem peak_iff {M L : Type} [Fintype M] [Fintype L] (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1)
    (hb : 0 < β) (hb' : β < 2*pi)
    (h : relative β (k η a) (l η a) = 0 ∨ k η a = 0 ∨ l η a = 0) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let x := k η a
    let y := l η a
    let P := peak R w (z₁ β β w x y) (z₂ β β w x y)
    P = 1 - mass (residual (bad η) (bad a)) ↔ β = pi ∨ y = 0 := by
  intro w R x y P
  have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos hb) (by linarith)
  have he : cos (β/2) = 0 ↔ β = pi := by
    constructor
    · intro hh
      have hh' := Real.arccos_cos (half_pos hb).le (by linarith)
      rw [hh,Real.arccos_zero] at hh'
      linarith
    · rintro rfl
      exact Real.cos_pi_div_two
  exact (Correction.peak_iff η a hη ha hw hu hs).trans
    ((Correction.mean_iff hw hu hs x y).symm.trans
      ((energy_iff hw hu hs x y h).trans (or_congr he Iff.rfl)))

end Qatlib.Papers.RecurGrover00.MainResults.Attainment
