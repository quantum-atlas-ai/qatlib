/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Folding an even spectrum with a complex filter

The two-sided overlap folds to the sum of the powers at opposite frequencies.
A bounded phase ramp on the unit control interval can have different Fourier
powers at those frequencies.

The model uses the Fourier convention in [WangLiuSoftCutoff2013], Eqs. (12a),
(14) and (15b), with fixed source
[arXiv:1210.1338v2](https://arxiv.org/pdf/1210.1338v2#page=3).
The identity below is for a finite frequency band; passing to the full integral
and proving the article's high-frequency no-go result are separate steps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory

namespace Qatlib.Papers.SoftCutoffDD12.MainResults.ComplexFilterOverlap

/-- Folding an even spectrum keeps the filter at each of the two orientations. -/
theorem fold_even_spectrum (spectrum power : ℝ → ℝ) (radius : ℝ)
    (heven : ∀ ω, spectrum (-ω) = spectrum ω)
    (hneg : IntervalIntegrable (fun ω => spectrum ω * power ω) volume (-radius) 0)
    (hpos : IntervalIntegrable (fun ω => spectrum ω * power ω) volume 0 radius)
    (hreflected : IntervalIntegrable (fun ω => spectrum ω * power (-ω)) volume 0 radius) :
    (∫ ω in -radius..radius, spectrum ω * power ω) =
      ∫ ω in (0 : ℝ)..radius, spectrum ω * (power ω + power (-ω)) := by
  have reflected :
      (∫ ω in (0 : ℝ)..radius, spectrum ω * power (-ω)) =
        ∫ ω in -radius..(0 : ℝ), spectrum ω * power ω := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := radius)
      (f := fun ω => spectrum ω * power ω)
    simpa only [heven, neg_zero] using h
  calc
    _ = (∫ ω in -radius..(0 : ℝ), spectrum ω * power ω) +
        (∫ ω in (0 : ℝ)..radius, spectrum ω * power ω) :=
      (intervalIntegral.integral_add_adjacent_intervals hneg hpos).symm
    _ = _ := by
      rw [← reflected, add_comm, ← intervalIntegral.integral_add hpos hreflected]
      simp only [mul_add]

/-- The source Fourier convention applied to a unit-duration bounded phase ramp. -/
noncomputable def rotatingFilter (ω : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..1,
    Complex.exp (-((Real.pi : ℝ) : ℂ) * Complex.I * (s : ℂ)) *
      Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ))

/-- The two frequency orientations need not have equal filter power. -/
theorem rotating_filter_values :
    rotatingFilter Real.pi = 1 ∧ rotatingFilter (-Real.pi) = 0 := by
  constructor
  · have h (s : ℝ) :
        Complex.exp (-((Real.pi : ℝ) : ℂ) * Complex.I * (s : ℂ)) *
          Complex.exp ((Real.pi : ℝ) * Complex.I * (s : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have harg : -((Real.pi : ℝ) : ℂ) * Complex.I * (s : ℂ) +
          ((Real.pi : ℝ) : ℂ) * Complex.I * (s : ℂ) = 0 := by ring
      rw [harg, Complex.exp_zero]
    unfold rotatingFilter
    simp_rw [h]
    simp
  · let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
    have h (s : ℝ) :
        Complex.exp (-((Real.pi : ℝ) : ℂ) * Complex.I * (s : ℂ)) *
          Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I * (s : ℂ)) =
        Complex.exp (c * (s : ℂ)) := by
      rw [← Complex.exp_add, Complex.ofReal_neg]
      congr 1
      simp only [c]
      ring
    unfold rotatingFilter
    simp_rw [h]
    rw [integral_exp_mul_complex hc]
    have he : Complex.exp c = 1 := by
      dsimp [c]
      rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    simp [he]

/-- Doubling the positive-frequency power differs from the true paired power. -/
theorem doubling_positive_frequency_mismatch :
    Complex.normSq (rotatingFilter Real.pi) +
        Complex.normSq (rotatingFilter (-Real.pi)) = 1 ∧
      2 * Complex.normSq (rotatingFilter Real.pi) = 2 := by
  rw [rotating_filter_values.1, rotating_filter_values.2]
  norm_num

end Qatlib.Papers.SoftCutoffDD12.MainResults.ComplexFilterOverlap
