/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.SpecialInputs

@[expose] public section

/-!
# Collinear means and the common phase

Real proportionality of the initial means forces the phase shift in
Equations (9)–(10) of arXiv:quant-ph/9807027v2 to be real when both
rotating components are nonzero. Their common phase still contributes
to the amplitude. A normalized two-address state shows why a real
amplitude on p. 3 requires an additional phase convention.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.RealRatio

open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.MeanCurve
open Qatlib.Papers.GroverArbAmp98.MainResults.SpecialInputs

variable {r m : ℕ}

/-- An identity for the signed difference of the two rotating masses.
The right hand side is a multiple of the determinant of the two means. -/
theorem difference (x : Amps r m) :
    ‖fplus x‖ ^ 2 - ‖fminus x‖ ^ 2 = 4 * sReal r m *
      ((kbar x 0).re * (lbar x 0).im - (kbar x 0).im * (lbar x 0).re) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    fplus, fminus, Complex.normSq_apply, Complex.normSq_apply, kbar_zero, lbar_zero]
  simp only [sC, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A real ratio gives equal radii. This product form also covers
two vanishing means, without dividing by a zero amplitude. -/
theorem balanced (x : Amps r m) {u : ℝ} (hu : lbar x 0 = u * kbar x 0) :
    ‖fplus x‖ = ‖fminus x‖ := by
  have h := difference x
  rw [hu, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linear_combination h

/-- The corresponding envelope in the source's ratio notation. -/
theorem envelope (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m)
    (hn : probMarked x + probUnmarked x = 1)
    (hk : kbar x 0 ≠ 0) {u : ℝ} (hu : lbar x 0 / kbar x 0 = u) :
    Pmax x = 1 - ∑ j, Complex.normSq (x.2 j - lbar x 0) :=
  equal_radii hr hm x hn (balanced x ((div_eq_iff hk).mp hu))

/-- The logarithmic phase is real in every compatible parametrization
with nonzero amplitude and equal rotating radii. -/
theorem phase_real {x : Amps r m} {a φ : ℂ} (ha : a ≠ 0) (hc : coordinates x a φ)
    (hb : ‖fplus x‖ = ‖fminus x‖) : φ.im = 0 := by
  rw [hc.1, hc.2, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp] at hb
  have h := Real.exp_injective (mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) hb)
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at h
  linarith

/-- Straight-line motion after fixing the common direction `a`. -/
theorem line_motion (hr : 1 ≤ r) (hm : 1 ≤ m) {x : Amps r m} {a φ : ℂ}
    (ha : a ≠ 0) (hc : coordinates x a φ) (hb : ‖fplus x‖ = ‖fminus x‖) (t : ℕ) :
    let u := (t : ℝ) * omega r m + φ.re
    kbar x t = a * ((stretch r m * Real.sin u : ℝ) : ℂ) ∧
      lbar x t = a * (Real.cos u : ℂ) := by
  have he : (φ.re : ℂ) = φ := by
    simpa only [phase_real ha hc hb, Complex.ofReal_zero, zero_mul, add_zero] using
      Complex.re_add_im φ
  intro u
  have hu : (u : ℂ) = (t : ℂ) * (omega r m : ℂ) + φ := by
    simp only [u, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, he]
  rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_cos, hu,
    (means hr hm hc t).1, (means hr hm hc t).2]
  exact ⟨by ring, rfl⟩

/-- With a real phase, the positive scalar in the source is the
squared modulus of the amplitude in any common phase convention. -/
theorem amplitude_mass (hr : 1 ≤ r) (hm : 1 ≤ m) {x : Amps r m} {a φ : ℂ}
    (ha : a ≠ 0) (hc : coordinates x a φ) (hb : ‖fplus x‖ = ‖fminus x‖) :
    ‖a‖ ^ 2 = ‖lbar x 0‖ ^ 2 + ‖kbar x 0‖ ^ 2 * ((r : ℝ) / m) := by
  have he := line_motion hr hm ha hc hb 0
  have hs : stretch r m ^ 2 * ((r : ℝ) / m) = 1 := by
    rw [stretch, Real.sq_sqrt (by positivity)]
    have hr' : (r : ℝ) ≠ 0 := by positivity
    have hm' : (m : ℝ) ≠ 0 := by positivity
    field_simp
  rw [he.1, he.2, norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [Nat.cast_zero, zero_mul, zero_add, mul_pow]
  linear_combination -‖a‖ ^ 2 * Real.sin φ.re ^ 2 * hs - ‖a‖ ^ 2 * Real.sin_sq_add_cos_sq φ.re

/-- The tangent formula with its nonzero denominator stated explicitly. -/
theorem tangent (hr : 1 ≤ r) (hm : 1 ≤ m) {x : Amps r m} {a φ : ℂ}
    (ha : a ≠ 0) (hc : coordinates x a φ) (hb : ‖fplus x‖ = ‖fminus x‖)
    (hl : lbar x 0 ≠ 0) :
    (Real.tan φ.re : ℂ) = sC r m * kbar x 0 / lbar x 0 := by
  have he := line_motion hr hm ha hc hb 0
  simp only [Nat.cast_zero, zero_mul, zero_add] at he
  have hs : sReal r m * stretch r m = 1 := by
    rw [sReal, stretch, ← Real.sqrt_mul (by positivity)]
    have hr' : (r : ℝ) ≠ 0 := by positivity
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [show (r : ℝ) / m * (m / (r : ℝ)) = 1 by field_simp, Real.sqrt_one]
  have hs' : sC r m * (stretch r m : ℂ) = 1 := by
    rw [sC, ← Complex.ofReal_mul, hs, Complex.ofReal_one]
  have hu : (Real.cos φ.re : ℂ) ≠ 0 :=
    (mul_ne_zero_iff.mp (he.2 ▸ hl : a * (Real.cos φ.re : ℂ) ≠ 0)).2
  rw [eq_div_iff hl, he.1, he.2, Real.tan_eq_sin_div_cos, Complex.ofReal_div,
    Complex.ofReal_mul]
  field_simp
  linear_combination -(Real.sin φ.re : ℂ) * hs'

/-- A common factor `i` on the two uniform amplitudes. -/
def imaginary : Amps 1 1 :=
  (fun _ => (Real.sqrt (1/2) : ℂ) * Complex.I, fun _ => (Real.sqrt (1/2) : ℂ) * Complex.I)

/-- The ratio is one and both means are nonzero, but every possible
amplitude has square `-1`. Thus no real amplitude satisfies the two
source equations before the common phase has been removed. -/
theorem phase_counterexample :
    probMarked imaginary + probUnmarked imaginary = 1 ∧
    kbar imaginary 0 ≠ 0 ∧ lbar imaginary 0 / kbar imaginary 0 = 1 ∧
    ‖fplus imaginary‖ = ‖fminus imaginary‖ ∧
    fplus imaginary * fminus imaginary = -1 ∧
    (∃ a φ : ℂ, a ≠ 0 ∧ coordinates imaginary a φ) ∧
    (∀ u : ℝ, (u : ℂ) ^ 2 ≠ fplus imaginary * fminus imaginary) := by
  have hx : (Real.sqrt (1/2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hk : kbar imaginary 0 = (Real.sqrt (1/2) : ℂ) * Complex.I := by
    simp [kbar_zero, imaginary, ampAvg]
  have hl : lbar imaginary 0 = kbar imaginary 0 := rfl
  have hk' : kbar imaginary 0 ≠ 0 := by
    rw [hk]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hb : fplus imaginary * fminus imaginary = -1 := by
    have h := product_means (by decide) imaginary
    rw [hl, hk, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hx] at h
    norm_num at h
    linear_combination h
  have hne := mul_ne_zero_iff.mp (show fplus imaginary * fminus imaginary ≠ 0 from
    hb.trans_ne (by norm_num))
  refine ⟨?_, hk', by rw [hl, div_self hk'], balanced imaginary (u := 1) ?_, hb,
    parameters imaginary hne.1 hne.2, fun u hu => ?_⟩
  · simp only [probMarked, probUnmarked, imaginary, Fin.sum_univ_one, Complex.normSq_mul,
      Complex.normSq_I, mul_one, Complex.normSq_ofReal, ← pow_two, hx]
    norm_num
  · rw [Complex.ofReal_one, one_mul, hl]
  · rw [hb, ← Complex.ofReal_pow] at hu
    have ht := congrArg Complex.re hu
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at ht
    linarith [sq_nonneg u]

end Qatlib.Papers.GroverArbAmp98.MainResults.RealRatio
