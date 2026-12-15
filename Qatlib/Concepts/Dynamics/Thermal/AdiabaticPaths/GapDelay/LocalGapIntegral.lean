/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Thermal.AdiabaticPaths.GapDelay.InterpolationSpectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Local inverse-gap integrals

The inverse square of the instantaneous gap gives a local schedule integral on intervals with
positive gap. The comparisons also apply to other positive integer powers, such as the inverse
cube in some adiabatic estimates. Relating these integrals to evolution error requires an
additional dynamical theorem.
-/

namespace Qatlib.Concepts.AdiabaticPaths.GapDelay

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
variable (hd : 2 ≤ Fintype.card I)

/-- The interval integral of the reciprocal of the instantaneous gap to power `p`.
The local inverse-square schedule uses `p = 2`. -/
noncomputable def inverseGapIntegral (p : ℕ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, (pathGap hA hB hd s ^ p)⁻¹

/-- A positive gap on a closed interval makes the inverse-power integrand interval-integrable. -/
theorem interval_integrable_inverse_gap (p : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hpos : ∀ s ∈ Set.Icc a b, 0 < pathGap hA hB hd s) :
    IntervalIntegrable (fun s => (pathGap hA hB hd s ^ p)⁻¹) volume a b :=
  (((continuous_path_gap hA hB hd).continuousOn.pow p).inv₀
    (fun s hs => pow_ne_zero p (ne_of_gt (hpos s hs)))).intervalIntegrable_of_Icc hab

/-- Positive constant lower and upper gap estimates bound the inverse-power integral
from above and below, respectively. -/
theorem inverse_gap_integral_bounds (p : ℕ) {a b δ D : ℝ} (hab : a ≤ b)
    (hδ : 0 < δ)
    (hlower : ∀ s ∈ Set.Icc a b, δ ≤ pathGap hA hB hd s)
    (hupper : ∀ s ∈ Set.Icc a b, pathGap hA hB hd s ≤ D) :
    (b - a) / D ^ p ≤ inverseGapIntegral hA hB hd p a b ∧
      inverseGapIntegral hA hB hd p a b ≤ (b - a) / δ ^ p := by
  have hpos s hs := hδ.trans_le (hlower s hs)
  have hi := interval_integrable_inverse_gap hA hB hd p hab hpos
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    (fun s hs => inv_anti₀ (pow_pos (hpos s hs) _) (pow_le_pow_left₀ (hpos s hs).le (hupper s hs) _))
  have hhi := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    (fun s hs => inv_anti₀ (pow_pos hδ _) (pow_le_pow_left₀ hδ.le (hlower s hs) _))
  simpa [inverseGapIntegral, intervalIntegral.integral_const, div_eq_mul_inv] using And.intro hlo hhi

/-- A positive global minimum bounds the inverse-gap cost on every ordered subinterval
of the interpolation interval. -/
theorem inverse_gap_integral_le_of_min_gap_pos (p : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hmin : 0 < minGap hA hB hd) :
    inverseGapIntegral hA hB hd p a b ≤ (b - a) / minGap hA hB hd ^ p := by
  have hlower s (hs : s ∈ Set.Icc a b) :=
    min_gap_le_path_gap hA hB hd ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hi := interval_integrable_inverse_gap hA hB hd p hab
    (fun s hs => hmin.trans_le (hlower s hs))
  have h := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    (fun s hs => inv_anti₀ (pow_pos hmin _) (pow_le_pow_left₀ hmin.le (hlower s hs) _))
  simpa [inverseGapIntegral, intervalIntegral.integral_const, div_eq_mul_inv] using h

/-- On a positive-gap interval within distance `r` of a point `t`, the local gap can grow
by at most the path Lipschitz constant times `r`. This gives a lower bound on the
inverse-square integral near a small gap. -/
theorem local_inverse_square_ge (a b t r : ℝ) (hab : a ≤ b)
    (hpos : ∀ s ∈ Set.Icc a b, 0 < pathGap hA hB hd s)
    (hnear : ∀ s ∈ Set.Icc a b, |s - t| ≤ r) :
    (b - a) / (pathGap hA hB hd t + 2 * ‖B - A‖ * r) ^ 2 ≤
      inverseGapIntegral hA hB hd 2 a b := by
  have hL : 0 ≤ 2 * ‖B - A‖ := by positivity
  have hu s (hs : s ∈ Set.Icc a b) :
      pathGap hA hB hd s ≤ pathGap hA hB hd t + 2 * ‖B - A‖ * r := by
    have h := (le_abs_self _).trans (abs_path_gap_sub_le hA hB hd s t)
    linarith [mul_le_mul_of_nonneg_left (hnear s hs) hL]
  have hi := interval_integrable_inverse_gap hA hB hd 2 hab hpos
  have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    (fun s hs => inv_anti₀ (pow_pos (hpos s hs) _) (pow_le_pow_left₀ (hpos s hs).le (hu s hs) _))
  simpa [inverseGapIntegral, intervalIntegral.integral_const, div_eq_mul_inv] using h

end Qatlib.Concepts.AdiabaticPaths.GapDelay
