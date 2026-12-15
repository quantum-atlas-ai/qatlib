/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.RotatedBornRecords
import Mathlib.Tactic

/-!
# Finite-ensemble multi-shot shadow variance

[ZhouLiuMulti23], Algorithm 1, equation (4) and Theorem 1. The observable
in the centered source formula may be supplied as O₀. Outcomes use the
physical Born record and the estimator uses the inverse measurement channel.
-/

@[expose] public section

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds

open Qatlib Matrix Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open scoped Classical BigOperators ComplexOrder

set_option backward.isDefEq.respectTransparency false

variable {S : Type} [Fintype S] {D : ℕ}

/-- Self-adjointness for the trace pairing identifies the inverse-snapshot
score with the diagonal of the rotated inverse-channel observable. -/
theorem inverse_score_diagonal (μ : FinDist S) (U : S → Operator D)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (O : Operator D) (u : S) (b : Fin D) :
    ensembleStatistic μ U hM O (u,b) =
      ((U u*((ensembleMeasurementEquiv μ U hM).symm O)*(U u)ᴴ) b b).re := by
  let V := (ensembleMeasurementEquiv μ U hM).symm O
  have hv : ensembleMeasurementMap μ U V = O := (ensembleMeasurementEquiv μ U hM).apply_symm_apply _
  have ht := ensembleMeasurementMap_trace_adjoint μ U V (ensembleSnapshot μ U hM (u,b))
  rw [ensembleMeasurementMap_snapshot, hv] at ht
  change (Matrix.trace (O*ensembleSnapshot μ U hM (u,b))).re = _
  rw [← ht, Matrix.trace_mul_comm V, rotated_trace_diagonal]

/-- Averaging the conditional inverse-snapshot score recovers the trace expectation of the input state. -/
private theorem score_mean (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) :
    μ.expect (fun u => (rotatedBornLaw U hU ρ hρ u).expect (fun b => ensembleStatistic μ U hM O (u,b))) =
      (Matrix.trace (O*ρ)).re := by
  rw [← ensemble_expect_statistic μ U hU hM ρ hρ O]
  simp only [FinDist.expect, Fintype.sum_prod_type, Finset.mul_sum,
    (finite_ensemble_actual_kraus_born S D μ U hU).2 ρ hρ, mul_assoc]
  rfl

/-- Γ₂ of equation (4) is the actual cross moment of two distinct shots sharing U.
The outer weighting occurs once, even when the two outcomes are equal. -/
theorem shared_shadow_cross_moment (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) :
    let p := rotatedBornLaw U hU ρ hρ
    let s := ensembleStatistic μ U hM O
    let weight := fun u b => ((U u*ρ*(U u)ᴴ) b b).re
    let value := fun u b => ((U u*((ensembleMeasurementEquiv μ U hM).symm O)*(U u)ᴴ) b b).re
    (sharedSettingPair μ p p).expect (fun z => s (z.1,z.2.1)*s (z.1,z.2.2)) =
      μ.expect (fun u => ∑ b, ∑ c, weight u b*value u b*(weight u c*value u c)) := by
  intro p s weight value
  rw [shared_setting_pair_expect μ p p (fun u b c => s (u,b)*s (u,c))]
  simp only [FinDist.expect, p, s, weight, value, rotated_born_prob, inverse_score_diagonal,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Equation (6) for the actual M-group average of K fresh state preparations
per setting. Γ₁ and Γ₂ are expanded into their measured finite sums and the
squared mean is the physical observable expectation. -/
theorem multi_shot_shadow_variance (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) {M K : ℕ} (hGroups : 0<M) (hShots : 0<K) :
    let p := rotatedBornLaw U hU ρ hρ
    let s := fun u b => ensembleStatistic μ U hM O (u,b)
    let weight := fun u b => ((U u*ρ*(U u)ᴴ) b b).re
    let value := fun u b => ((U u*((ensembleMeasurementEquiv μ U hM).symm O)*(U u)ᴴ) b b).re
    (independentSampleLaw (fun _ : Fin M => settingShots μ p K)).variance
      (FinDist.avg (groupAverage s)) =
      ((μ.expect (fun u => ∑ b, weight u b*(value u b)^2))/(K:ℝ) +
        (1-1/(K:ℝ))*μ.expect (fun u => ∑ b, ∑ c, weight u b*value u b*(weight u c*value u c)) -
        (Matrix.trace (O*ρ)).re^2)/(M:ℝ) := by
  intro p s weight value
  rw [multi_shot_variance μ p s hGroups hShots, score_mean μ U hU hM ρ O hρ,
    shared_shadow_cross_moment μ U hU hM ρ O hρ]
  simp only [FinDist.expect, p, s, weight, value, rotated_born_prob, inverse_score_diagonal]

/-- Subtracting a constant from each sample subtracts it from its nonempty average. -/
private theorem avg_sub_const {X : Type} (f : X → ℝ) (c : ℝ) {K : ℕ}
    (hK : 0 < K) (ω : Fin K → X) :
    FinDist.avg (fun x => f x - c) ω = FinDist.avg f ω - c := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [FinDist.avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_div]
  field_simp

/-- The variance in Theorem 1 is unchanged on replacing the measured observable
by its traceless part. Each physical inverse snapshot has unit trace, so the
subtracted contribution is constant across all shots and all settings. -/
theorem shadow_variance_traceless (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hM : Function.Bijective (ensembleMeasurementMap μ U)) (ρ O : Operator D)
    (hρ : IsDensityOperator ρ) {M K : ℕ} (hm : 0 < M) (hk : 0 < K) :
    let p := independentSampleLaw (fun _ : Fin M => settingShots μ (rotatedBornLaw U hU ρ hρ) K)
    let statistic := fun A : Operator D => FinDist.avg (groupAverage
      (fun u b => ensembleStatistic μ U hM A (u,b)))
    p.variance (statistic O) = p.variance (statistic (O - (O.trace / D) • 1)) := by
  intro p statistic
  let c := O.trace / D
  have score (o : S × Fin D) : ensembleStatistic μ U hM (O - c • 1) o =
      ensembleStatistic μ U hM O o - c.re := by
    simp only [ensembleStatistic, sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub,
      Matrix.trace_smul, ensembleSnapshot_trace μ U hU hM, smul_eq_mul, mul_one, Complex.sub_re]
  have perGroup (z : S × (Fin K → Fin D)) :
      groupAverage (fun u b => ensembleStatistic μ U hM (O - c • 1) (u,b)) z =
        groupAverage (fun u b => ensembleStatistic μ U hM O (u,b)) z - c.re := by
    simp only [groupAverage, score, avg_sub_const _ _ hk]
  have sample : statistic (O - c • 1) = fun ω => statistic O ω - c.re := by
    funext ω
    change FinDist.avg _ ω = FinDist.avg _ ω - _
    rw [← avg_sub_const _ c.re hm ω]
    exact congrArg (fun f => FinDist.avg f ω) (funext perGroup)
  rw [show O.trace / (D : ℂ) = c from rfl, sample]
  have mean : p.expect (fun ω => statistic O ω - c.re) = p.expect (statistic O) - c.re := by
    simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
  simp only [FinDist.variance, mean, sub_sub_sub_cancel_right]

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
