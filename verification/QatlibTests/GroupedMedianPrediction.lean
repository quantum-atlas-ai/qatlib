/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.ThriftyShadow22.MainResults.BatchConfidence
public import Qatlib.Papers.ThriftyShadow22.MainResults.ConfidenceBoundary
public import Qatlib.Papers.MultiShotShad22.MainResults.MedianPrediction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Ordinary consumers of repeated-setting median predictions

[HelsenWalter2023], Figure 1(b) and p. 2, and [ZhouLiuMulti23], Appendix B.
-/

@[expose] public section
namespace QatlibTests.GroupedMedianPrediction
open Qatlib Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ThriftyShadow22.MainResults
open Qatlib.Papers.MultiShotShad22.MainResults
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [Fintype S] {D : ℕ}

/-- At the admissible one-batch qubit schedule the actual failure probability
exceeds the requested δ, using the original observable and printed radius. -/
theorem single_read_fails_confidence :
    let δ := Real.exp (-1/64)
    let ρ : Operator 2 := (1/2:ℂ) • 1
    let p := Qatlib.Concepts.PauliClifford.ExactRank.pauliRecordDist ρ
      Qatlib.Concepts.ShadowModels.ShadowVariance.tensorPurityMixedDensity
    let f := Qatlib.Concepts.PauliClifford.ExactRank.pauliSnapshotValue 0 (fun _ => 1)
    let θ := (Matrix.trace (Qatlib.Concepts.PauliClifford.ExactRank.pauliObservable 0 (fun _ => 1)*ρ)).re
    δ < (independentSampleLaw (fun _ : Fin 1 => p)).probEvent
      (fun ω : Fin 1 → Fin 1 → (Fin 3 × Bool) =>
        Real.sqrt (32*p.variance f*Real.log (1/δ)/(1:ℝ)) < |p.medianOfMeans f ω-θ|) := by
  have counter := one_batch_confidence_counterexample
  dsimp only at counter ⊢
  rw [counter.2.2.2.2.2]
  exact counter.2.1

/-- With 48 shots, eight batches and three shots per circuit, every batch
contains two independent circuits. Its confidence radius agrees with the
printed radius at δ = exp(-1), a logarithmic grid point. -/
theorem eight_batches_of_two (μ : FinDist S) (U : S → Operator D)
    (hu : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ) (hi : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ O : Operator D) (hρ : IsDensityOperator ρ) :
    let p := settingShots μ (rotatedBornLaw U hu ρ hρ) 3
    let f := groupAverage (fun u b => ensembleStatistic μ U hi O (u,b))
    batchMass p (fun ω : Fin 8 → Fin 2 → S × (Fin 3 → Fin D) =>
      Real.sqrt (32*p.variance f*Real.log (1/Real.exp (-1))/16) <
        |p.medianOfMeans f ω-(Matrix.trace (O*ρ)).re|) ≤ Real.exp (-1) := by
  intro p f
  have hl : Real.log (1/Real.exp (-1))=1 := by simp [Real.log_inv]
  have ceil : 8=⌈8*Real.log (1/Real.exp (-1))⌉₊ := by rw [hl]; norm_num
  have h := (rounded_group_confidence (N:=48) (R:=3) μ U hu hi ρ O hρ _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by norm_num)) ceil (by decide) (by decide) (by decide)).2.2
  have grid := exact_grid_radius (m:=2) (K:=8) (by decide) (by decide) (p.variance f) (Real.exp (-1))
    (by rw [hl]; norm_num)
  norm_num only [Nat.cast_ofNat] at grid
  rw [←grid]
  exact h

/-- Two nonzero observables share a tape of five batches in the coordinatewise
rule at δ=1/2. Every group has exactly three physical shots. -/
theorem two_observable_coordinates {m : ℕ} (hm : 0<m) (μ : FinDist S) (U : S → Operator D)
    (hu : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ) (hi : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ : Operator D) (O : Fin 2 → Operator D) (hρ : IsDensityOperator ρ) (hw : ∀ i, 0<‖O i‖)
    (ε : ℝ) (he : 0<ε)
    (budget : let p := settingShots μ (rotatedBornLaw U hu ρ hρ) 3
      let f := fun i => groupAverage (fun u b => ensembleStatistic μ U hi (O i) (u,b))
      34*(∑ i, ‖O i‖)^2 * largestVarianceRatio (by decide : 0<2) p f (fun i => ‖O i‖) ≤ (m:ℝ)*ε^2) :
    let p := settingShots μ (rotatedBornLaw U hu ρ hρ) 3
    let f := fun i => groupAverage (fun u b => ensembleStatistic μ U hi (O i) (u,b))
    batchMass p (fun ω : Fin 5 → Fin m → S × (Fin 3 → Fin D) =>
      ε < |(∑ i, p.medianOfMeans (f i) ω)-(Matrix.trace ((∑ i, O i)*ρ)).re|) ≤ 1/2 := by
  apply coordinate_median_prediction (by decide) μ U hu hi ρ O hρ hw (by decide) (by decide) hm ε _ he
    (by norm_num) _ budget
  norm_num only [Nat.cast_ofNat]
  rw [show (8:ℝ)=2^3 by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

/-- Estimating their sum directly at the same confidence takes three batches
and uses the variance of the summed observable. -/
theorem direct_sum_three_batches {m : ℕ} (hm : 0<m) (μ : FinDist S) (U : S → Operator D)
    (hu : ∀ u, U u ∈ Matrix.unitaryGroup (Fin D) ℂ) (hi : Function.Bijective (ensembleMeasurementMap μ U))
    (ρ : Operator D) (O : Fin 2 → Operator D) (hρ : IsDensityOperator ρ) (ε : ℝ) (he : 0<ε)
    (budget : 34*(settingShots μ (rotatedBornLaw U hu ρ hρ) 3).variance
      (groupAverage (fun u b => ensembleStatistic μ U hi (∑ i, O i) (u,b))) ≤ (m:ℝ)*ε^2) :
    let p := settingShots μ (rotatedBornLaw U hu ρ hρ) 3
    let f := groupAverage (fun u b => ensembleStatistic μ U hi (∑ i, O i) (u,b))
    batchMass p (fun ω : Fin 3 → Fin m → S × (Fin 3 → Fin D) =>
      ε < |p.medianOfMeans f ω-(Matrix.trace ((∑ i, O i)*ρ)).re|) ≤ 1/2 := by
  apply direct_median_prediction μ U hu hi ρ (∑ i, O i) hρ (by decide) (by decide) hm ε _ he
    (by norm_num) _ budget
  rw [show (2:ℝ)/(1/2)=2^2 by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

end QatlibTests.GroupedMedianPrediction
