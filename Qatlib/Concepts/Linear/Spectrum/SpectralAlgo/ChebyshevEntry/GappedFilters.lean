/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SpectralAlgo.ChebyshevEntry.GaussSampling
public import Qatlib.Concepts.Linear.Transforms.SignalPrimitive.PhaseFrontend.SignPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gapped reciprocal, sign and window polynomials

The reciprocal uses a finite geometric series in the first-kind mode `(1 - T₂) / 2`.
The sign filter reuses the iterated cubic sign construction, and the window subtracts
two shifted and rescaled sign filters. The error bounds keep both sides of the reciprocal
gap and both transition gaps of the window. The reciprocal here is unscaled.
-/

@[expose] public section

namespace Qatlib.Concepts.SpectralAlgo.ChebyshevEntry

open Polynomial
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open scoped BigOperators

/-- The first-kind Chebyshev combination whose value is `1 - x²`. -/
noncomputable def reciprocalResidual : ℝ[X] :=
  Polynomial.C (1 / 2) * (1 - Polynomial.Chebyshev.T ℝ 2)

/-- The residual evaluates to `1 - x²` at every real input. -/
theorem reciprocal_residual_eval (x : ℝ) : reciprocalResidual.eval x = 1 - x ^ 2 := by
  simp [reciprocalResidual, Polynomial.Chebyshev.T_two]
  ring

/-- The `m`-term geometric reciprocal filter, multiplied by the first Chebyshev mode. -/
noncomputable def reciprocalFilter (m : ℕ) : ℝ[X] :=
  Polynomial.Chebyshev.T ℝ 1 * ∑ j ∈ Finset.range m, reciprocalResidual ^ j

/-- Multiplying the filter value by its input leaves the exact geometric residual. -/
theorem mul_reciprocal_filter_eval (m : ℕ) (x : ℝ) :
    x * (reciprocalFilter m).eval x = 1 - (1 - x ^ 2) ^ m := by
  simp only [reciprocalFilter, eval_mul, Polynomial.Chebyshev.T_one, eval_X, eval_finsetSum,
    eval_pow, reciprocal_residual_eval]
  rw [← mul_assoc, ← pow_two]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- On the two bands `δ ≤ |x| ≤ 1`, the unscaled reciprocal error is bounded uniformly by
`(1 - δ²)^m / δ`. -/
theorem reciprocal_filter_error (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 →
      |(reciprocalFilter m).eval x - x⁻¹| ≤ (1 - δ ^ 2) ^ m / δ := by
  intro x hgap hunit
  have hx' : 0 < |x| := hδ.trans_le hgap
  have hx : x ≠ 0 := abs_pos.mp hx'
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hres : 0 ≤ 1 - x ^ 2 := by
    rw [hsq]
    nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hunit)]
  have hle : 1 - x ^ 2 ≤ 1 - δ ^ 2 := by
    rw [hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hgap) (show 0 ≤ |x| + δ by positivity)]
  have he : (reciprocalFilter m).eval x - x⁻¹ = -((1 - x ^ 2) ^ m) / x := by
    apply (eq_div_iff hx).mpr
    rw [sub_mul, inv_mul_cancel₀ hx, mul_comm ((reciprocalFilter m).eval x),
      mul_reciprocal_filter_eval]
    ring
  rw [he, abs_div, abs_neg, abs_of_nonneg (pow_nonneg hres _)]
  exact div_le_div₀ (pow_nonneg (hres.trans hle) _) (pow_le_pow_left₀ hres hle _) hδ hgap

/-- One cubic sharpening step in the Chebyshev basis, `(9 T₁ - T₃) / 8`. -/
noncomputable def chebyshevSignStep : ℝ[X] :=
  Polynomial.C (1 / 8) *
    (Polynomial.C 9 * Polynomial.Chebyshev.T ℝ 1 - Polynomial.Chebyshev.T ℝ 3)

/-- The Chebyshev cubic step is exactly the sharpening map used by the sign filter. -/
theorem chebyshev_sign_step_eval (x : ℝ) :
    chebyshevSignStep.eval x = (3 * x - x ^ 3) / 2 := by
  have h3 := eval_chebyshev_succ_succ 1 x
  norm_num [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_two] at h3
  simp only [chebyshevSignStep, eval_mul, eval_sub, eval_C, h3,
    Polynomial.Chebyshev.T_one, eval_X]
  ring

/-- The iterated sign polynomial is obtained by composing with the two-mode Chebyshev cubic. -/
theorem sign_polynomial_succ_eq_chebyshev_comp (m : ℕ) :
    signPolynomial (m + 1) = chebyshevSignStep.comp (signPolynomial m) := by
  apply Polynomial.funext
  intro x
  rw [eval_comp, chebyshev_sign_step_eval, signPolynomial_eval_succ]

/-- The Chebyshev cubic composition approximates sign uniformly on both gapped bands. -/
theorem chebyshev_sign_error (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 →
      |(signPolynomial m).eval x - Real.sign x| ≤ signPolynomialError δ m := by
  intro x hgap hunit
  rw [abs_sub_comm]
  exact signPolynomial_error_le m hδ hgap hunit

/-- A sign difference window, with each shifted input divided by two to fit the unit interval
when the input and the thresholds lie in that interval. -/
noncomputable def windowFilter (m : ℕ) (a b : ℝ) : ℝ[X] :=
  Polynomial.C (1 / 2) *
    ((signPolynomial m).comp (Polynomial.C (1 / 2) * (X - Polynomial.C a)) -
      (signPolynomial m).comp (Polynomial.C (1 / 2) * (X - Polynomial.C b)))

/-- Away from the two window boundaries by at least `2 * δ`, the window approximates the
indicator of the open interval with the same uniform tolerance as a single sign filter. -/
theorem window_filter_error (m : ℕ) {a b δ : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (hab : a ≤ b) (hδ : 0 < δ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, 2 * δ ≤ |x - a| → 2 * δ ≤ |x - b| →
      |(windowFilter m a b).eval x - (if a < x ∧ x < b then 1 else 0)| ≤
        signPolynomialError δ m := by
  intro x hx hxa hxb
  have bound (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hg : 2 * δ ≤ |x - y|) :
      |(signPolynomial m).eval ((1 / 2 : ℝ) * (x - y)) -
        Real.sign ((1 / 2 : ℝ) * (x - y))| ≤ signPolynomialError δ m := by
    apply chebyshev_sign_error m hδ
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    · exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have ha' : x ≠ a := by
    intro h
    rw [h, sub_self, abs_zero] at hxa
    linarith
  have hb' : x ≠ b := by
    intro h
    rw [h, sub_self, abs_zero] at hxb
    linarith
  have he : (if a < x ∧ x < b then (1 : ℝ) else 0) =
      (1 / 2) * (Real.sign ((1 / 2 : ℝ) * (x - a)) -
        Real.sign ((1 / 2 : ℝ) * (x - b))) := by
    rcases lt_or_gt_of_ne ha' with hl | hl
    · have hr : x < b := hl.trans_le hab
      rw [ite_eq_right (by exact fun h => hl.not_gt h.1),
        Real.sign_of_neg (by linarith : (1 / 2 : ℝ) * (x - a) < 0),
        Real.sign_of_neg (by linarith : (1 / 2 : ℝ) * (x - b) < 0)]
      ring
    · rcases lt_or_gt_of_ne hb' with hr | hr
      · rw [ite_eq_left ⟨hl, hr⟩, Real.sign_of_pos (by linarith : 0 < (1 / 2 : ℝ) * (x - a)),
          Real.sign_of_neg (by linarith : (1 / 2 : ℝ) * (x - b) < 0)]
        ring
      · rw [ite_eq_right (by exact fun h => hr.not_gt h.2),
          Real.sign_of_pos (by linarith : 0 < (1 / 2 : ℝ) * (x - a)),
          Real.sign_of_pos (by linarith : 0 < (1 / 2 : ℝ) * (x - b))]
        ring
  simp only [windowFilter, eval_mul, eval_C, eval_sub, eval_comp, eval_X]
  rw [he, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri := abs_sub_le
    ((signPolynomial m).eval ((1 / 2 : ℝ) * (x - a)) -
      Real.sign ((1 / 2 : ℝ) * (x - a))) 0
    ((signPolynomial m).eval ((1 / 2 : ℝ) * (x - b)) -
      Real.sign ((1 / 2 : ℝ) * (x - b)))
  rw [show ∀ A B C D : ℝ, A - B - (C - D) = A - C - (B - D) by intros; ring]
  simp only [sub_zero, zero_sub, abs_neg] at htri
  linarith [bound a ha hxa, bound b hb hxb]

end Qatlib.Concepts.SpectralAlgo.ChebyshevEntry
