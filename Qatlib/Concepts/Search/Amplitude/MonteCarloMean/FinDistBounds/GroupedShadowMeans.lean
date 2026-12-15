/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.MultiShotShadow
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.BatchMedianConfidence

/-!
# Mean of a repeated-setting inverse-shadow score

Both the circuit-reuse median and the multi-shot median center their actual
group payoff at the physical trace. [HelsenWalter2023], p. 2;
[ZhouLiuMulti23], Appendix B.
-/

@[expose] public section
namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped Classical BigOperators ComplexOrder

/-- The mean of one group of freshly prepared Born outcomes is the trace
of the original observable against the prepared state, for any positive reuse. -/
theorem grouped_shadow_expect {S : Type} [Fintype S] {D R : ℕ} (μ : FinDist S)
    (U : S → Operator D) (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) (hR : 0 < R) :
    (settingShots μ (rotatedBornLaw U hU ρ hρ) R).expect
      (groupAverage (fun u b => ensembleStatistic μ U hM O (u,b))) = (Matrix.trace (O*ρ)).re := by
  rw [group_mean μ _ _ hR, ← ensemble_expect_statistic μ U hU hM ρ hρ O]
  simp only [FinDist.expect, Fintype.sum_prod_type, Finset.mul_sum,
    (finite_ensemble_actual_kraus_born S D μ U hU).2 ρ hρ, mul_assoc]
  rfl

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
