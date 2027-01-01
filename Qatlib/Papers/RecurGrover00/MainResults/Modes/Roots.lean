/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Spectrum

@[expose] public section

/-!
# Nontrivial reference rotations have two distinct roots on interior weights
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

open Qatlib.Foundations.PureStateMath
open Component Word
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

variable {β γ w : ℝ}

/-- Positive frequency strictly below a half turn in the mixing case. -/
theorem interior (γ : ℝ) (hw : 0 < w) (hu : w < 1) (hβ : phase β ≠ 1) :
    0 < ω β γ w ∧ ω β γ w < pi := by
  have hc := characteristic β γ hw.le hu.le
  constructor
  · apply lt_of_le_of_ne (Real.arccos_nonneg _)
    intro h
    change 0 = ω β γ w at h
    rw [← h, Real.cos_zero] at hc
    exact hβ (endpoint (γ := γ) hw hu (by rw [← hc,one_pow]))
  · apply lt_of_le_of_ne (Real.arccos_le_pi _)
    intro h
    change ω β γ w = pi at h
    rw [h, Real.cos_pi] at hc
    exact hβ (endpoint (γ := γ) hw hu (by rw [← hc];norm_num))

/-- The denominator shared by (3.36) and (3.37) is then nonzero. -/
theorem distinct (γ : ℝ) (hw : 0 < w) (hu : w < 1) (hβ : phase β ≠ 1) :
    phase (minus β γ w) - phase (plus β γ w) ≠ 0 := by
  have ho := interior γ hw hu hβ
  have hs := Real.sin_pos_of_pos_of_lt_pi ho.1 ho.2
  rw [gap]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _))
    (by exact_mod_cast hs.ne')

/-- The second row of the eigenvector matrix can divide by b. -/
theorem coupling (hu : w < 1) (hβ : phase β ≠ 1) : bb β w ≠ 0 := by
  exact mul_ne_zero (sub_ne_zero.mpr hβ.symm)
    (sub_ne_zero.mpr (by exact_mod_cast hu.ne' : (1:ℂ) ≠ (w:ℂ)))

end Qatlib.Papers.RecurGrover00.MainResults.Modes
