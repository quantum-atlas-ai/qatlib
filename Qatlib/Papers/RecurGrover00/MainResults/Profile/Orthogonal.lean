/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Metric

@[expose] public section

/-!
# Distinct modes are perpendicular in the input probability metric
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Profile

open Word Modes
open Real (pi sqrt)

/-- Evaluating products of two scaled modes pulls out the scalar coefficients. -/
theorem scaled (w : ℝ) (p m r s : ℂ) :
    pair w p (p*r) m (m*s) = star p*m * pair w 1 r 1 s := by
  simp only [pair,star_mul,star_one]
  ring

/-- The two mode directions in (3.31) are orthogonal in the physical metric,
without assuming that the real-time extrema occur at integer times. -/
theorem orthogonal (β γ : ℝ) {w : ℝ} (hw : 0 < w) (hu : w < 1)
    (hβ : phase β ≠ 1) :
    let p := phase (plus β γ w)
    let m := phase (minus β γ w)
    let r := (p - aa β γ w)/bb β w
    let s := (m - aa β γ w)/bb β w
    pair w 1 r 1 s = 0 := by
  intro p m r s
  have h := (basis β γ hw hu hβ).2
  have hp := h p (Or.inl rfl)
  have hm := h m (Or.inr rfl)
  have hh := isometry w β γ 1 r 1 s
  simp only [mul_one] at hh
  dsimp only [r,s] at hh
  rw [hp.1,hp.2,hm.1,hm.2,scaled] at hh
  have hn : star p * m - 1 ≠ 0 := by
    intro he
    have hc : p*(star p*m-1) = m-p := by
      have ee : star p*p = 1 := unit _
      linear_combination m * ee
    exact distinct γ hw hu hβ (by rw [← hc, he, mul_zero])
  exact (mul_eq_zero.mp (sub_mul (star p*m) 1 _ |>.trans
    (by rw [hh,one_mul,sub_self]))).resolve_left hn

end Qatlib.Papers.RecurGrover00.MainResults.Profile
