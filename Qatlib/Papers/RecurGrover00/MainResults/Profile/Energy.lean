/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Orthogonal

@[expose] public section

/-!
# The modal representation preserves probability for arbitrary real shifts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Profile

open Word Modes
open Real (pi sqrt)

/-- Squared norm of the two projections onto the reference components. -/
def energy (w : ℝ) (x y : ℂ) : ℝ := w*‖x‖^2 + (1-w)*‖y‖^2

/-- A vector's weighted overlap is its energy. -/
theorem pair_self (w : ℝ) (x y : ℂ) :
    pair w x y x y = (energy w x y : ℂ) := by
  simp only [pair,energy,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,Complex.star_def]
  ring

/-- Orthogonality eliminates all cross terms in a two-mode superposition. -/
theorem diagonal (w : ℝ) (r s u v : ℂ) (h : pair w 1 r 1 s = 0) :
    energy w (u-v) (r*u-s*v) =
      energy w 1 r * ‖u‖^2 + energy w 1 s * ‖v‖^2 := by
  have hw : star (w:ℂ) = w := by rw [Complex.star_def,Complex.conj_ofReal]
  have hs : pair w 1 s 1 r = 0 := by
    have he := congrArg star h
    simp only [pair,star_add,star_mul,star_one,star_sub,star_star,hw,star_zero] at he
    simp only [pair,star_one]
    linear_combination he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,← pair_self,← pair_self,← pair_self]
  have hh (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = star z*z := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self];rfl
  rw [hh,hh]
  simp only [pair,star_sub,star_mul,star_one] at h hs ⊢
  linear_combination -(star u*v) * h - (star v*u) * hs

/-- Aligning the two marked terms keeps the total energy unchanged. -/
theorem aligned (w : ℝ) (r s u v : ℂ) (h : pair w 1 r 1 s = 0) :
    energy w (u-v) (r*u-s*v) =
      w * (‖u‖+‖v‖)^2 + (1-w)*‖r*(‖u‖:ℂ) + s*(‖v‖:ℂ)‖^2 := by
  have he := diagonal w r s (‖u‖:ℂ) (-(‖v‖:ℂ)) h
  rw [diagonal w r s u v h]
  simp only [sub_neg_eq_add,mul_neg,norm_neg,Complex.norm_real,Real.norm_of_nonneg
    (norm_nonneg _)] at he
  rw [← he,energy, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖v‖)]

end Qatlib.Papers.RecurGrover00.MainResults.Profile
