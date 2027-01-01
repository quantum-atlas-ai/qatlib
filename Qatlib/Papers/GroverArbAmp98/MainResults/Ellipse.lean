/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.MeanCurve

@[expose] public section

/-!
# Axes of the mean-amplitude ellipses

In Equations (9) and (10) of arXiv:quant-ph/9807027v2, sine and
cosine differ by a translation of the real parameter. Their plane
curves therefore have the same axes up to a positive scale.
The phase shift by `π/2` in the parameter does not rotate a major
axis by `π/2` in the complex plane. We describe the full real curves,
without claiming that all extrema are attained at integer iterations.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.Ellipse

open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.MeanCurve

/-- A parametrization with its real angle already shifted by the real part
of the initial phase. -/
def locus (a : ℂ) (b u : ℝ) : ℂ :=
  a * Complex.cos ((u : ℂ) + (b : ℂ) * Complex.I)

/-- Real and imaginary coordinates in the frame oriented along `a`. -/
theorem frame (a : ℂ) (b u : ℝ) :
    locus a b u =
      a * (((Real.cosh b * Real.cos u : ℝ) : ℂ) -
        ((Real.sinh b * Real.sin u : ℝ) : ℂ) * Complex.I) := by
  rw [locus, Complex.cos_add_mul_I]
  push_cast
  ring

/-- Squared radius of the curve. Its maximum occurs in direction `a`
and the minor radius uses the absolute value of the hyperbolic sine. -/
theorem radius_sq (a : ℂ) (b u : ℝ) :
    ‖locus a b u‖ ^ 2 = ‖a‖ ^ 2 * (Real.sinh b ^ 2 + Real.cos u ^ 2) := by
  rw [frame, norm_mul, mul_pow]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have h := Real.cosh_sq_sub_sinh_sq b
  have h' := Real.sin_sq_add_cos_sq u
  linear_combination Real.cos u ^ 2 * h + Real.sinh b ^ 2 * h'

/-- Both semiaxes, with equality witnesses at zero and `π/2`. -/
theorem semiaxes (a : ℂ) (b : ℝ) :
    locus a b 0 = (Real.cosh b : ℂ) * a ∧
    locus a b (Real.pi / 2) = -(Real.sinh b : ℂ) * Complex.I * a ∧
    ‖locus a b 0‖ = ‖a‖ * Real.cosh b ∧
    ‖locus a b (Real.pi / 2)‖ = ‖a‖ * |Real.sinh b| ∧
    ∀ u : ℝ, ‖locus a b (Real.pi / 2)‖ ≤ ‖locus a b u‖ ∧
      ‖locus a b u‖ ≤ ‖locus a b 0‖ := by
  have hl : locus a b 0 = (Real.cosh b : ℂ) * a := by
    rw [frame]
    simp [mul_comm]
  have hs : locus a b (Real.pi / 2) = -(Real.sinh b : ℂ) * Complex.I * a := by
    rw [frame]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero,
      Complex.ofReal_zero]
    ring
  refine ⟨hl, hs, ?_, ?_, fun u => ?_⟩
  · rw [hl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), mul_comm]
  · rw [hs, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_comm]
  · constructor
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [radius_sq, radius_sq, Real.cos_pi_div_two, zero_pow (by decide), add_zero]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [radius_sq, radius_sq, Real.cos_zero, one_pow]
      have hu : Real.cos u ^ 2 ≤ 1 := by
        linarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.sin u)]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hu _) (sq_nonneg _)

/-- The perpendicular radius is strictly smaller for every nonzero `a`.
This excludes the printed major-axis rotation on p. 4. -/
theorem perpendicular_shorter {a : ℂ} (ha : a ≠ 0) (b : ℝ) :
    ‖locus a b (Real.pi / 2)‖ < ‖locus a b 0‖ := by
  apply lt_of_not_ge
  intro h
  apply (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 2))
  rw [radius_sq, radius_sq, Real.cos_pi_div_two, Real.cos_zero, zero_pow (by decide),
    one_pow, add_zero]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) (pow_pos (norm_pos_iff.mpr ha) _)

/-- A sine mean traces the same curve with a quarter-period parameter
shift. The entire plane is scaled by the single positive factor. -/
theorem phase_translation (a φ : ℂ) (θ : ℝ) :
    a * Complex.cos ((θ : ℂ) + φ) = locus a φ.im (θ + φ.re) ∧
    a * Complex.sin ((θ : ℂ) + φ) = locus a φ.im (θ + φ.re - Real.pi/2) := by
  have h := Complex.re_add_im φ
  unfold locus
  push_cast
  constructor
  · rw [add_assoc, h]
  · rw [show (θ : ℂ) + φ.re - Real.pi / 2 + φ.im * Complex.I =
        (θ + φ) - Real.pi / 2 by linear_combination h, Complex.cos_sub_pi_div_two]

/-- The actual orbit is sampled on the two aligned curves. -/
theorem sampled_axes {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {x : Amps r m}
    {a φ : ℂ} (hp : coordinates x a φ) (t : ℕ) :
    let θ := (t : ℝ) * omega r m + φ.re
    lbar x t = locus a φ.im θ ∧
      kbar x t = (stretch r m : ℂ) * locus a φ.im (θ - Real.pi/2) := by
  have h := phase_translation a φ (t * omega r m)
  rw [Complex.ofReal_mul, Complex.ofReal_natCast] at h
  rw [(means hr hm hp t).1, (means hr hm hp t).2, mul_assoc (stretch r m : ℂ)]
  exact ⟨h.1, congrArg (fun z : ℂ => (stretch r m : ℂ) * z) h.2⟩

/-- The marked mean has both lengths scaled by `√(m/r)`. -/
theorem marked_axes {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {a : ℂ} (ha : a ≠ 0) (b : ℝ) :
    let c := stretch r m
    0 < c ∧ ‖(c : ℂ) * locus a b 0‖ = c * (‖a‖ * Real.cosh b) ∧
      ‖(c : ℂ) * locus a b (Real.pi / 2)‖ = c * (‖a‖ * |Real.sinh b|) ∧
      ‖(c : ℂ) * locus a b (Real.pi / 2)‖ < ‖(c : ℂ) * locus a b 0‖ := by
  intro c
  have hp : 0 < c := by unfold c stretch; positivity
  have h := semiaxes a b
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact ⟨hp, congrArg (c * ·) h.2.2.1, congrArg (c * ·) h.2.2.2.1,
    mul_lt_mul_of_pos_left (perpendicular_shorter ha b) hp⟩

end Qatlib.Papers.GroverArbAmp98.MainResults.Ellipse
