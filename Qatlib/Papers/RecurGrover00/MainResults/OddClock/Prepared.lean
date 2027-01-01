/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Schedule.Example
public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Sign

@[expose] public section

/-!
# The measured phase with the reference itself as the initial distribution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.OddClock

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- The signed two-mode expression is a shifted sine when the prepared
column is used twice, as at the end of p. 6. -/
theorem sum (hw : 0 < w) (hu : w < 1) (t : ℕ) :
    let d := ω pi pi w
    (cos (d*t):ℂ)*scale w 1 + Complex.I * sin (d*t) * transfer pi w 1 1 =
      (sin (d/2+d*t):ℂ) := by
  intro d
  have hs : sin (d/2) = sqrt w := by
    simpa using Equal.half hw.le hu.le (show 0 ≤ sin (pi/2) by simp)
  have hc : cos (d/2) = sqrt (1-w) := Repair.sign_radius hw.le hu.le
  have he : phase (-(pi/2)) = -Complex.I := by
    rw [cartesian,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
    simp
  rw [Real.sin_add,hs,hc,Repair.sign_transfer hw hu,lead,he,scale,scale]
  simp only [Complex.ofReal_add,Complex.ofReal_mul]
  linear_combination -(sin (d*t):ℂ) * (sqrt (1-w):ℂ) * Complex.I_sq

/-- For every physical reference with interior marked weight and matched
sign rotations, the measured probability at n is sin²((2n+1)ω/2). -/
theorem success {M L : Type} [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]
    (η : QState (StateIndex M L)) (hη : Normalized η)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (n : ℕ) :
    let d := ω pi pi (mass (good η))
    generalizedSuccess pi pi η η n = sin (d/2+d*n)^2 := by
  intro d
  obtain ⟨hx,hy,hr,_,_⟩ := Repair.optimal η hη hw hu
  have ht := Equal.time pi η η hη hw hu (show 0 < sin (pi/2) by simp) n
  dsimp only at ht
  rw [hx,hy,sum hw hu n] at ht
  have he (u : ℂ) : mass (good η) * ‖u‖^2 = ‖scale (mass (good η)) u‖^2 := by
    rw [scale_norm,mul_pow,Real.sq_sqrt hw.le]
  rw [Word.readout,probability,hr,zero_add]
  change mass (good η) * ‖k η (orbit pi pi η η n)‖^2 = _
  rw [he,ht,norm_mul,norm_pow,norm_neg,phase_norm,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Qatlib.Papers.RecurGrover00.MainResults.OddClock
