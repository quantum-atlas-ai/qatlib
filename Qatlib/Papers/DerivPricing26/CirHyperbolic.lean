/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A hyperbolic bound for the CIR bridge

[HermanEtAl2026DerivPricing], Lemma B.3 of the
[arXiv v1 preprint](https://arxiv.org/abs/2602.03725v1) bounds the hyperbolic factor
in the conditional characteristic function of the integrated CIR process. The square of
the complex argument has nonnegative real part, so its imaginary component has magnitude
at most that of its real component. The estimate uses the complex modulus and holds at
every real Fourier frequency with the same constant. The characteristic function and its
Fourier inversion are outside the scope of this estimate.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.DerivPricing26.CirHyperbolic

/-- The modulus of `sinh z` dominates the absolute real hyperbolic sine of its real part. -/
private theorem abs_sinh_re_le_norm_sinh (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.sinh z‖ := by
  have hdecomp : (↑z.re : ℂ) + (↑z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have hparts : Complex.sinh z =
      (↑(Real.sinh z.re * Real.cos z.im) : ℂ) +
        (↑(Real.cosh z.re * Real.sin z.im) : ℂ) * Complex.I := by
    conv_lhs => rw [← hdecomp, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]
  have hre : (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
    rw [hparts]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have him : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
    rw [hparts]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, Complex.sq_norm,
    Complex.normSq_apply, hre, him]
  have hc := Real.cosh_sq_sub_sinh_sq z.re
  have ht := Real.sin_sq_add_cos_sq z.im
  have h : (Real.sinh z.re * Real.cos z.im) ^ 2 + (Real.cosh z.re * Real.sin z.im) ^ 2
      = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
    calc
      _ = Real.sinh z.re ^ 2 * (Real.sin z.im ^ 2 + Real.cos z.im ^ 2) +
          (Real.cosh z.re ^ 2 - Real.sinh z.re ^ 2) * Real.sin z.im ^ 2 := by ring
      _ = _ := by rw [hc, ht]; ring
  nlinarith [sq_nonneg (Real.sin z.im)]

/-- The paper's bound for every Fourier frequency, with positive mean reversion and step,
`γ(a) = (κ² - 2σ²ia)^(1/2)` the principal complex square root. -/
theorem cir_sinh_ratio_le (κ σ Δ : ℝ) (hκ : 0 < κ) (hΔ : 0 < Δ) :
    ∀ a : ℝ,
      let γ := ((κ : ℂ) ^ 2 - 2 * (σ : ℂ) ^ 2 * Complex.I * (a : ℂ)) ^ ((1 / 2 : ℝ) : ℂ)
      ‖γ / Complex.sinh (γ * (Δ : ℂ))‖ ≤ Real.sqrt 2 / Δ := by
  intro a γ
  let z := γ * (Δ : ℂ)
  have hγ : γ ^ 2 = (κ : ℂ) ^ 2 - 2 * (σ : ℂ) ^ 2 * Complex.I * (a : ℂ) := by
    have hexp : (↑(2 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by
      norm_num [Complex.ofReal_div]
    dsimp [γ]
    rw [← Complex.cpow_nat_mul, hexp, Complex.cpow_one]
  have hz : 0 < (z ^ 2).re := by
    change 0 < ((γ * (Δ : ℂ)) ^ 2).re
    rw [mul_pow, hγ]
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re]
    positivity
  have hsector : z.im ^ 2 < z.re ^ 2 := by
    rw [pow_two, Complex.mul_re] at hz
    nlinarith
  have hsinh : |z.re| ≤ |Real.sinh z.re| := by
    by_cases hr : 0 ≤ z.re
    · rw [abs_of_nonneg hr]
      exact (Real.self_le_sinh_iff.mpr hr).trans (le_abs_self _)
    · have hh := Real.self_le_sinh_iff.mpr (show 0 ≤ -z.re by linarith)
      rw [Real.sinh_neg] at hh
      rw [abs_of_neg (lt_of_not_ge hr)]
      exact hh.trans (neg_le_abs _)
  have hnorm : ‖z‖ ≤ Real.sqrt 2 * ‖Complex.sinh z‖ := by
    calc
      ‖z‖ ≤ Real.sqrt 2 * |z.re| := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm,
          Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
        nlinarith
      _ ≤ Real.sqrt 2 * ‖Complex.sinh z‖ :=
        mul_le_mul_of_nonneg_left (hsinh.trans (abs_sinh_re_le_norm_sinh z)) (by positivity)
  rw [show ‖z‖ = ‖γ‖ * Δ by simp [z, Complex.norm_real, Real.norm_eq_abs, hΔ.le]] at hnorm
  have hre : z.re ≠ 0 := by
    intro heq
    rw [heq, zero_pow (by decide)] at hsector
    exact (not_lt_of_ge (sq_nonneg _)) hsector
  have hs : 0 < ‖Complex.sinh z‖ :=
    (abs_pos.mpr hre).trans_le (hsinh.trans (abs_sinh_re_le_norm_sinh z))
  rw [norm_div, le_div_iff₀ hΔ, div_mul_eq_mul_div₀]
  exact (div_le_iff₀ hs).2 hnorm

end Qatlib.Papers.DerivPricing26.CirHyperbolic
