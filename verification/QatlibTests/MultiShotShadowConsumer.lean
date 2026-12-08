/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.MultiShotShad22.MainResults.CrossShadowVariance
import Mathlib.Tactic

/-!
# Ordinary consumers of the grouped shadow variance formulas

[ZhouLiuMulti23], Theorem 1, uses independent setting groups and multiple
fresh preparations at a common setting inside each group.
-/

set_option autoImplicit false

namespace QatlibTests.MultiShotShadowConsumer

open Qatlib Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.MultiShotShad22.MainResults
open scoped Classical ComplexOrder

variable {S : Type} [Fintype S] {D : ℕ}

/-- With one shot per setting, the variance of the actual record average depends on the single-outcome second moment. -/
theorem single_shot_variance (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) {M : ℕ} (hm : 0 < M) :
    let O₀ := O - (O.trace / D) • 1
    (independentSampleLaw (fun _ : Fin M => settingShots μ (rotatedBornLaw U hU ρ hρ) 1)).variance
      (FinDist.avg (groupAverage (fun u b => ensembleStatistic μ U hM O (u, b)))) =
      (gammaOne μ U hM ρ O₀ - (Matrix.trace (O₀ * ρ)).re ^ 2) / M := by
  simpa using grouped_variance_eq μ U hU hM ρ O hρ (K := 1) hm (by decide)

/-- Two fresh shots at each common setting give equal coefficients on the two maximal moments. -/
theorem two_shot_variance_bound (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) {M : ℕ} (hm : 0 < M) :
    let O₀ := O - (O.trace / D) • 1
    (independentSampleLaw (fun _ : Fin M => settingShots μ (rotatedBornLaw U hU ρ hρ) 2)).variance
      (FinDist.avg (groupAverage (fun u b => ensembleStatistic μ U hM O (u, b)))) ≤
      (shadowMomentMax μ U hM O₀ / 2 + crossShadowNorm μ U hM O₀ ^ 2 / 2) / M := by
  intro O₀
  calc
    _ ≤ _ := grouped_variance_le μ U hU hM ρ O hρ (K := 2) hm (by decide)
    _ = _ := by
      norm_num
      ring

end QatlibTests.MultiShotShadowConsumer
