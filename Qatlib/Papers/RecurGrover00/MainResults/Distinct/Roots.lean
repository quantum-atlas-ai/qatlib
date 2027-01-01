/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Distinct.Chord

@[expose] public section

/-!
# Root labels, frequency and complex gap errors away from phase matching
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Distinct

open Word Modes
open Real (pi sqrt sin cos)
variable {β γ w : ℝ}

/-- A uniform form of (4.3) with a nonvanishing denominator once
the weight is sufficiently small compared with the squared phase gap. -/
theorem gap_control (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 < sin (offset β γ))
    (hg : 8*w ≤ sin (offset β γ)^2) :
    let d := offset β γ
    let δ := phase (minus β γ w) - phase (plus β γ w)
    ‖δ - 2*Complex.I*phase ((β+γ)/2)*sin d‖ * sin d ≤ 8*w ∧
      sin d ≤ ‖δ‖ := by
  intro d δ
  have h := sine_bound hw hu hs
  have ht : sin d ≤ 2*sin (ω β γ w) := by
    apply le_of_mul_le_mul_right _ hs
    have hu' : (sin d - sin (ω β γ w)) * sin d ≤ 4*w := by
      exact le_trans (mul_le_mul_of_nonneg_right (show sin d - sin (ω β γ w) ≤ |sin (ω β γ w)-sin d| by
        rw [abs_sub_comm];exact le_abs_self _) hs.le) h
    linarith
  unfold δ
  rw [gap]
  constructor
  · rw [← mul_sub,← Complex.ofReal_sub,norm_mul,norm_mul,norm_mul,
      Complex.norm_ofNat,Complex.norm_I,phase_norm,Complex.norm_real,Real.norm_eq_abs]
    linarith
  · rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,phase_norm,
      Complex.norm_real,Real.norm_of_nonneg (by linarith [show 0 < sin d from hs] :
        0 ≤ sin (ω β γ w))]
    linarith

/-- Both branches approach the limiting phases with an explicit rate. -/
theorem branch (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 < sin (offset β γ)) :
    let d := offset β γ
    let a := (β+γ)/2
    ‖phase (plus β γ w) + phase (a+d)‖ * sin d ≤ 6*w ∧
    ‖phase (minus β γ w) + phase (a-d)‖ * sin d ≤ 6*w := by
  intro d a
  have h (r s : ℝ) : ‖-phase (a+r)+phase (a+s)‖ = ‖phase r - phase s‖ := by
    rw [phase_add,phase_add,neg_add_eq_sub,← mul_sub,norm_mul,phase_norm,one_mul,norm_sub_rev]
  rw [plus,minus,half_turn,half_turn,h,sub_eq_add_neg a,sub_eq_add_neg a,h]
  have hp := phase_bound hw hu hs
  refine ⟨hp,?_⟩
  rw [chord,show (-ω β γ w - -d)/2 = -((ω β γ w-d)/2) by ring,Real.sin_neg,abs_neg,← chord]
  exact hp

/-- Explicit linear approximation of the angular frequency. -/
theorem speed (hw : 0 ≤ w) (hu : w ≤ 1) (hs : 0 < sin (offset β γ))
    (hh : offset β γ ≤ pi) :
    |ω β γ w-offset β γ| ≤ (3*pi/sin (offset β γ))*w := by
  have ha := arc (u := ω β γ w) (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    (show 0 ≤ offset β γ by unfold offset;positivity) hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right ha hs.le,
    mul_le_mul_of_nonneg_left (phase_bound hw hu hs) Real.pi_pos.le]

end Qatlib.Papers.RecurGrover00.MainResults.Distinct
