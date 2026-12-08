/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.MultiShotShad22.MainResults.GroupedCovariance
import Mathlib.Tactic.NormNum

/-! Independent consumers of the same-record covariance and direct integer budget. -/

@[expose] public section

namespace QatlibTests.MultiShotCovariance

open Qatlib Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.MultiShotShad22.MainResults
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

/-- The ordinary importer consumes the certificate for the closed covariance target. -/
theorem use_covariance : eq29Spec := eq29_certificate

/-- The ordinary importer consumes the direct confidence and measured budget certificate. -/
theorem use_budget : eq31Spec := eq31_certificate

/-- With one shot per setting the cross-outcome term disappears for every physical finite tape. -/
theorem one_shot_covariance {S : Type} [Fintype S] {D M : ℕ} (hm : 0 < M)
    (μ : FinDist S) (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O P : Operator D)
    (hρ : IsDensityOperator ρ) :
    recordCov (shadowTape μ U hU ρ hρ M 1) (shadowMean μ U hM O) (shadowMean μ U hM P) =
      (gammaOnePair μ U hM ρ O P - (Matrix.trace (O * ρ)).re * (Matrix.trace (P * ρ)).re) / M := by
  simpa using born_shadow_covariance μ U hU hM ρ O P hρ hm (by decide : 0 < (1 : ℕ))

/-- At two shots the same-outcome and shared-setting moments both contribute with weight one half. -/
theorem two_shot_covariance {S : Type} [Fintype S] {D M : ℕ} (hm : 0 < M)
    (μ : FinDist S) (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O P : Operator D)
    (hρ : IsDensityOperator ρ) :
    recordCov (shadowTape μ U hU ρ hρ M 2) (shadowMean μ U hM O) (shadowMean μ U hM P) =
      (gammaOnePair μ U hM ρ O P / 2 + (1 / 2 : ℝ) * gammaTwoPair μ U hM ρ O P -
        (Matrix.trace (O * ρ)).re * (Matrix.trace (P * ρ)).re) / M := by
  have h := born_shadow_covariance μ U hU hM ρ O P hρ hm (by decide : 0 < (2 : ℕ))
  norm_num at h ⊢
  exact h

end QatlibTests.MultiShotCovariance
