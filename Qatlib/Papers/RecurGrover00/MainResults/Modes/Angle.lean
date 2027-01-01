/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Phases

@[expose] public section

/-!
# The frequency of (3.30), with the repeated-root case isolated
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

open Word
open Real (pi sqrt)

/-- The reference-weighted cosine in the characteristic equation. -/
def cosine (β γ w : ℝ) : ℝ :=
  w * Real.cos ((β+γ)/2) + (1-w) * Real.cos ((β-γ)/2)

/-- The principal frequency includes both endpoints until nondegeneracy is established. -/
def ω (β γ w : ℝ) : ℝ := Real.arccos (cosine β γ w)

/-- Convexity places the frequency equation in the domain of arccos. -/
theorem cosine_range (β γ : ℝ) {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) :
    -1 ≤ cosine β γ w ∧ cosine β γ w ≤ 1 := by
  unfold cosine
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((β+γ)/2)) hw,
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((β-γ)/2)) (sub_nonneg.mpr hu)]
  · linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one ((β+γ)/2)) hw,
      mul_le_mul_of_nonneg_left (Real.cos_le_one ((β-γ)/2)) (sub_nonneg.mpr hu)]

/-- Equation (3.30) in the original range. -/
theorem characteristic (β γ : ℝ) {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) :
    Real.cos (ω β γ w) = cosine β γ w :=
  Real.cos_arccos (cosine_range β γ hw hu).1 (cosine_range β γ hw hu).2

private theorem end_phase {u t : ℝ} (he : Real.cos u = t) (ht : t^2 = 1) :
    phase u = t := by
  have hs : Real.sin u = 0 := by
    apply sq_eq_zero_iff.mp
    have hh := Real.sin_sq_add_cos_sq u
    rw [he,ht] at hh
    linarith
  rw [cartesian,he,hs]
  simp

/-- Reaching an endpoint in the open weight interval forces a trivial
reference phase. This is exactly the case where (3.31) divides by zero. -/
theorem endpoint {β γ w : ℝ} (hw : 0 < w) (hu : w < 1) (h : cosine β γ w ^ 2 = 1) :
    phase β = 1 := by
  let u := (β+γ)/2
  let v := (β-γ)/2
  have eq : Real.cos u = Real.cos v := by
    have hj : 0 ≤ w * (1-w) * (Real.cos u - Real.cos v)^2 := by
      have : 0 < 1-w := sub_pos.mpr hu
      positivity
    have ht : w * (1-w) * (Real.cos u - Real.cos v)^2 ≤ 0 := by
      change (w * Real.cos u + (1-w) * Real.cos v)^2 = 1 at h
      have hc (x : ℝ) : Real.cos x ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x]
      linarith only [h,mul_le_mul_of_nonneg_left (hc u) hw.le,
        mul_le_mul_of_nonneg_left (hc v) (sub_nonneg.mpr hu.le)]
    have hd := (mul_eq_zero.mp (le_antisymm ht hj)).resolve_left
      (mul_ne_zero hw.ne' (sub_pos.mpr hu).ne')
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  have hc : cosine β γ w = Real.cos v := by
    change w * Real.cos u + (1-w) * Real.cos v = _
    rw [eq]
    ring
  rw [hc] at h
  have hβ : β = u+v := by unfold u v; ring
  rw [hβ,phase_add,end_phase eq h,end_phase rfl h,← Complex.ofReal_mul,← sq,h,Complex.ofReal_one]

end Qatlib.Papers.RecurGrover00.MainResults.Modes
