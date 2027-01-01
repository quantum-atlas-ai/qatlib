/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Distinct.Chord
public import Qatlib.Papers.RecurGrover00.MainResults.Match.Counter

@[expose] public section

/-!
# Unequal phases at an exact quarter turn on a two-coordinate database
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Near

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Match

/-- Difference of the two powers at any time in terms of their true angle. -/
theorem powers (β γ w : ℝ) (n : ℕ) :
    ‖phase (plus β γ w)^n-phase (minus β γ w)^n‖ = 2*|sin (ω β γ w*n)| := by
  rw [ramp,ramp,Distinct.chord]
  congr 3
  unfold plus minus
  ring

/-- A direct identity for the unmarked input and reference rotation π.
The oracle rotation remains arbitrary. -/
theorem quarter (hw : 0 < w) (hu : w < 1) (γ : ℝ) (n : ℕ)
    (ht : ω pi γ w * n = pi/2) :
    sin (ω pi γ w)^2 * success pi γ (Example.reference w) outside n = 4*w*(1-w) := by
  let η := Example.reference w
  have hη := Example.normalized_ref hw.le hu.le
  have hβ := Equal.nontrivial (show 0 < sin (pi/2) by simp)
  have he := Example.weight hw.le
  obtain ⟨hx,hr,hy,_⟩ := outside_data hw hu
  have hf := (solution pi γ η outside hη (by rwa [he]) (by rwa [he]) hβ n).1
  rw [he,hx] at hf
  let p := phase (plus pi γ w)
  let m := phase (minus pi γ w)
  let y := l η outside
  let x := k η (orbit pi γ η outside n)
  have hh : (m-p)*x = -(bb pi w*y)*(p^n-m^n) := by
    have hn : m-p ≠ 0 := distinct γ hw hu hβ
    change x = _ at hf
    simp only [z₁,z₂,coefficient,mul_zero,zero_sub] at hf
    rw [hf]
    change (m-p)*(_/(m-p)*p^n - _/(m-p)*m^n) = _
    field_simp
    ring
  have hb : bb pi w = 2 * ((1-w:ℝ):ℂ) := by
    rw [bb,cartesian,Real.cos_pi,Real.sin_pi,Complex.ofReal_zero,Complex.ofReal_sub,
      Complex.ofReal_neg,Complex.ofReal_one]
    ring
  have hj : ‖m-p‖ = 2 * sin (ω pi γ w) := by
    have hl := interior γ hw hu hβ
    unfold m p
    rw [gap,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,phase_norm,
      Complex.norm_real,Real.norm_of_nonneg (Real.sin_pos_of_pos_of_lt_pi hl.1 hl.2).le]
    ring
  have hg : ‖p^n-m^n‖ = 2 := by
    unfold p m
    rw [powers,ht,Real.sin_pi_div_two,abs_one,mul_one]
  have hz := congrArg norm hh
  rw [norm_mul,hj,norm_mul,norm_neg,norm_mul,hg,hb,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hu.le)] at hz
  rw [probability,he,hr,zero_add]
  change _ * (w * ‖x‖^2) = _
  change (1-w)*‖y‖^2 = 1 at hy
  have hs := congrArg (fun z : ℝ => z^2) hz
  linear_combination w/4 * hs + 4*w*(1-w)*hy

end Qatlib.Papers.RecurGrover00.MainResults.Near
