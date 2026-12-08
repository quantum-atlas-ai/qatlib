/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ThriftyMagic24.CrossMoment
import Mathlib.Tactic.Ring

/-!
# Consume the repeated Born measurement variance

At the same finite random setting, independently prepared copies give the
reuse variance. A downstream estimator combines the single-record variance
with the four-copy marginal that represents the conditional score.
-/

@[expose] public noncomputable section
namespace QatlibTests.ThriftyMagic24

open Qatlib Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ThriftyMagic24.CrossMoment
open scoped Classical ComplexOrder Kronecker

set_option autoImplicit false

/-- With two fresh copies, half the total variance comes from the single-shot variance
and half comes from the centered four-copy contraction. -/
theorem two_shot_variance {S : Type} [Fintype S] {D : ℕ}
    (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) (hO : O.IsHermitian) :
    let A := (ensembleMeasurementEquiv μ U hM).symm O
    (settingShots μ (rotatedBornLaw U hU ρ hρ) 2).variance
      (groupAverage (fun u b => ensembleStatistic μ U hM O (u, b))) =
      ((ensembleRecordLaw μ U hU ρ hρ).variance (ensembleStatistic μ U hM O) +
        (Matrix.trace (fourthCrossMoment μ U * ((A ⊗ₖ ρ) ⊗ₖ (A ⊗ₖ ρ)))).re -
        (Matrix.trace (O * ρ)).re^2) / 2 := by
  intro A
  rw [repeated_shot_variance μ U hU hM ρ O hρ (by decide),
    setting_variance_trace μ U hU hM ρ O hρ hO]
  ring

/-- Consume the finite four-copy identity through the exported proposition. -/
theorem use_four_copy_variance : FourCopyVariance := four_copy_variance

end QatlibTests.ThriftyMagic24
