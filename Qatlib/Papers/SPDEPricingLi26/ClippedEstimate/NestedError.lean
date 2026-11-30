/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Clipping an inner price estimate

The proof of [SPDEPricingLi26], Theorem 4 in
[arXiv:2606.31076v1](https://arxiv.org/abs/2606.31076v1) clips each inner estimate
to the interval containing the true conditional price. A deterministic radius bounding
the target almost surely and a probability bound on inner failure suffice for the
mean-square estimate. The probability law includes any randomness of the inner estimator.
-/

public section

open MeasureTheory

namespace Qatlib.Papers.SPDEPricingLi26.ClippedEstimate

/-- Clip a real estimate to the interval with endpoints `-R` and `R`. -/
@[expose] def clipPrice (R x : ℝ) : ℝ := max (-R) (min R x)

/-- If the exact price lies in the clipping interval almost surely, the squared
error of the clipped estimator is bounded in expectation by the squared success
tolerance plus the squared interval diameter times the failure probability.
The radius is shared by all levels, while the tolerances and failure bounds can vary. -/
theorem clipped_price_mean_square_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 ≤ R)
    (price : Ω → ℝ) (estimate : ℕ → Ω → ℝ)
    (success : ℕ → Set Ω) (tolerance : ℕ → ℝ)
    (hprice : Measurable price) (hestimate : ∀ n, Measurable (estimate n))
    (hbounded : ∀ᵐ ω ∂μ, |price ω| ≤ R)
    (hs : ∀ n, MeasurableSet (success n))
    (htol : ∀ n, 0 ≤ tolerance n)
    (hgood : ∀ n, ∀ᵐ ω ∂μ, ω ∈ success n → |estimate n ω - price ω| ≤ tolerance n) :
    ∀ n, (∫ ω, (clipPrice R (estimate n ω) - price ω) ^ 2 ∂μ) ≤
      tolerance n ^ 2 + (2 * R) ^ 2 * (μ (success n)ᶜ).toReal := by
  intro n
  let err (ω : Ω) := (clipPrice R (estimate n ω) - price ω) ^ 2
  let extra : Ω → ℝ := (success n)ᶜ.indicator (fun _ => (2 * R) ^ 2)
  have hextra : Integrable extra μ := (integrable_const _).indicator (hs n).compl
  have herr : Measurable err :=
    ((measurable_const.max (measurable_const.min (hestimate n))).sub hprice).pow_const 2
  have hpoint : ∀ᵐ ω ∂μ, err ω ≤ tolerance n ^ 2 + extra ω := by
    filter_upwards [hbounded, hgood n] with ω hp hg
    have hp' := abs_le.mp hp
    have hlo : -R ≤ clipPrice R (estimate n ω) := le_max_left _ _
    have hhi : clipPrice R (estimate n ω) ≤ R :=
      max_le (by linarith) (min_le_left _ _)
    by_cases hω : ω ∈ success n
    · have he := abs_le.mp (hg hω)
      have hclip : |clipPrice R (estimate n ω) - price ω| ≤ tolerance n := by
        apply abs_le.mpr
        constructor
        · have hmin : price ω - tolerance n ≤ min R (estimate n ω) :=
            le_min ((sub_le_self _ (htol n)).trans hp'.2) (by linarith)
          have hlow : price ω - tolerance n ≤ clipPrice R (estimate n ω) :=
            hmin.trans (le_max_right (-R) (min R (estimate n ω)))
          linarith
        · have hmax : clipPrice R (estimate n ω) ≤ price ω + tolerance n :=
            max_le (hp'.1.trans (le_add_of_nonneg_right (htol n)))
              ((min_le_right _ _).trans (by linarith))
          linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hclip 2
      simpa [err, extra, Set.indicator_of_notMem (show ω ∉ (success n)ᶜ from
        fun h => h hω), sq_abs] using hsq
    · have hclip : |clipPrice R (estimate n ω) - price ω| ≤ 2 * R :=
        abs_le.mpr ⟨by linarith [hp'.2, hlo], by linarith [hp'.1, hhi]⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hclip 2
      rw [sq_abs] at hsq
      simpa [err, extra, Set.indicator_of_mem (show ω ∈ (success n)ᶜ from hω)] using
        hsq.trans (le_add_of_nonneg_left (sq_nonneg (tolerance n)))
  have hmajor : Integrable (fun ω => tolerance n ^ 2 + extra ω) μ :=
    (integrable_const _).add hextra
  have herrInt : Integrable err μ := hmajor.mono' herr.aestronglyMeasurable <| by
    filter_upwards [hpoint] with ω hω
    simpa [Real.norm_of_nonneg (show 0 ≤ err ω from sq_nonneg _)] using hω
  calc
    (∫ ω, err ω ∂μ) ≤ ∫ ω, tolerance n ^ 2 + extra ω ∂μ :=
      integral_mono_ae herrInt hmajor hpoint
    _ = _ := by
      rw [integral_add (integrable_const _) hextra]
      simp [extra, integral_indicator (hs n).compl, measureReal_def, mul_comm]

end Qatlib.Papers.SPDEPricingLi26.ClippedEstimate
