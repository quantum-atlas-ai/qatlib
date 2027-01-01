/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Transfer

@[expose] public section

/-!
# The envelope as a norm identity, before and after an asymptotic approximation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Word Modes
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- Squared envelope of two projected amplitudes. The exact second input
is the transfer term. Replacing it by its leading approximation costs error. -/
def score (x v : ℂ) : ℝ := ((‖v+x‖+‖v-x‖)/2)^2

/-- The identity used between Eqs. (4.16) and (4.17). -/
theorem score_eq (x v : ℂ) :
    score x v = (‖x‖^2 + ‖v‖^2 + ‖x^2-v^2‖)/2 := by
  rw [score,div_pow,abs_sum_sq_identity,norm_sub_rev]
  ring

/-- The envelope dominates both squared coordinate norms. -/
theorem lower (x v : ℂ) : ‖x‖^2 ≤ score x v ∧ ‖v‖^2 ≤ score x v := by
  rw [score_eq]
  have hn := abs_norm_sub_norm_le (x^2) (v^2)
  rw [norm_pow,norm_pow,abs_le] at hn
  constructor <;> linarith

/-- Upper bound by the sum of the two squared coordinate norms. -/
theorem upper (x v : ℂ) : score x v ≤ ‖x‖^2 + ‖v‖^2 := by
  rw [score_eq]
  have h := norm_sub_le (x^2) (v^2)
  rw [norm_pow,norm_pow] at h
  linarith

/-- Exact version of the expression underlying (4.16). -/
theorem exact_peak (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2))
    (x y : ℂ) (R : ℝ) :
    Profile.peak R w (z₁ β β w x y) (z₂ β β w x y) =
      R + score (scale w x) (transfer β w x y) := by
  obtain ⟨h₁,h₂⟩ := recover_both hw hu hs x y
  rw [Profile.peak, score, ← h₁, ← h₂]
  simp only [norm_mul,scale_norm,Complex.norm_ofNat]
  generalize ‖z₁ β β w x y‖ = a
  generalize ‖z₂ β β w x y‖ = b
  rw [show (2 * (sqrt w * a) + 2 * (sqrt w * b))/2 = sqrt w * (a+b) by ring,
    mul_pow,Real.sq_sqrt hw.le]

/-- If both amplitudes are real up to a common phase and the second
dominates the first, the envelope is exactly the second squared modulus. -/
theorem collinear {x v : ℝ} (h : x ≤ v) (h' : -x ≤ v) :
    score (x:ℂ) v = v^2 := by
  rw [score,← Complex.ofReal_add,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ v+x),Real.norm_of_nonneg (by linarith : 0 ≤ v-x)]
  ring

end Qatlib.Papers.RecurGrover00.MainResults.Equal
