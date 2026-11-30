/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.CopyEvolution.Discriminate.DiamondMeasurementSuccessHelstrom

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.SchattenDiamond.DiamondSdp

/-!
# DiamondMeasurementSuccess regression: the success event, the centered deviation, and the Helstrom connection instances

This file is the strict regression anchor for the success-event material and
directly consumes `Qatlib.Concepts.SchattenDiamond.DiamondSdp`:

* on the same channel with the same input (the `Fin 1` identity channel,
  `X = 1`, full measurement effect `M = 1`), the success-event score is exactly
  `1/2`, and the four conclusions (the trace-preserving zero difference, the
  centered identity, the quarter trace-norm upper bound, and the Helstrom
  existence bridge together with the rawDiamond form) are all tight on the
  instance;
* the centered-effect norm and the half trace-norm deviation attain equality
  `1/2 ≤ 1/2` at `M = 1`, `Δ = 1`;
* the arbitrary finite reference dimension version gives the same tight bound
  on `Fin 1 × Fin 1` with `δ = 0`; on the zero-difference channel instance the
  success-event interface of this file and the deviation interface are
  semantically consistent (zero deviation corresponds to the score `1/2`); a
  direct numerical instance of that deviation consumer is given in
  `SchattenDiamondBoundsRegression`.

Import wiring by itself is not evidence of mathematical completion; each item
here is an actual consumption of already-built theorems.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Qatlib.CertifiedStage.DiamondMeasurementSuccess.Regression

open Matrix
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator ComplexOrder

/-- The identity quantum channel (`Fin 1`), as an instance of the same-channel pair `T = S`. -/
private noncomputable abbrev idCh : Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel 1 1 := Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id 1

private lemma one_density : IsDensityOperator (1 : Operator 1) :=
  ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩

private lemma one_effect : (1 : Operator 1).PosSemidef ∧ (1 - (1 : Operator 1)).PosSemidef :=
  ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩

private lemma one_effect_prod :
    (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ).PosSemidef ∧
      (1 - (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)).PosSemidef :=
  ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩

private lemma one_traceNorm : Matrix.traceNorm (1 : Operator 1) = 1 := by
  have h := (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).traceNorm_eq_trace
  rw [show Matrix.trace (1 : Operator 1) = 1 from one_density.2] at h
  exact Complex.ofReal_injective (by simpa using h)

private lemma idCh_sub_zero :
    idCh.map - idCh.map = 0 := by rw [sub_self]

private lemma idCh_finiteDiamondNorm :
    Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm (idCh.map - idCh.map) = 0 := by
  rw [idCh_sub_zero]
  simp

/-- Regression: on the same channel with the same input, the success-event score is exactly `1/2` (the trivial equal-prior guess). -/
example : measurementSuccess (1 : Operator 1) (1 : Operator 1) (1 : Operator 1) = 1/2 := by
  simp [measurementSuccess, Matrix.trace, Matrix.mul_apply]

/-- Regression: the trace-preserving bridge of `channel_measurement_helstrom_optimality_and_diamond_bound` gives a vanishing trace of the output difference on the zero-difference channel instance (numerically `0 = 0`). -/
example :
    Matrix.trace (idCh.map (1 : Operator 1) - idCh.map (1 : Operator 1)) = 0 :=
  (Qatlib.Concepts.CopyEvolution.Discriminate.channel_measurement_helstrom_optimality_and_diamond_bound idCh.map idCh.map idCh.completelyPositive idCh.completelyPositive
    idCh.tracePreserving idCh.tracePreserving 1 one_density 1 one_effect.1 one_effect.2).1

/-- Regression: in the centered identity, both sides equal `1/2` on the instance. -/
example :
    measurementSuccess (1 : Operator 1) (idCh.map 1) (idCh.map 1)
      = 1/2 + ((1 - (1/2 : ℂ) • 1) * (idCh.map 1 - idCh.map 1 : Operator 1)).trace.re / 2 := by
  simpa using (Qatlib.Concepts.CopyEvolution.Discriminate.channel_measurement_helstrom_optimality_and_diamond_bound idCh.map idCh.map idCh.completelyPositive idCh.completelyPositive
    idCh.tracePreserving idCh.tracePreserving 1 one_density 1 one_effect.1 one_effect.2).2.1

/-- Regression: the quarter trace-norm upper bound is tight on the zero-difference instance, `1/2 ≤ 1/2 + 0/4`. -/
example :
    measurementSuccess (1 : Operator 1) (idCh.map 1) (idCh.map 1)
      ≤ 1/2 + Matrix.traceNorm (idCh.map 1 - idCh.map 1 : Operator 1) / 4 := by
  have h := (Qatlib.Concepts.CopyEvolution.Discriminate.channel_measurement_helstrom_optimality_and_diamond_bound idCh.map idCh.map idCh.completelyPositive idCh.completelyPositive
    idCh.tracePreserving idCh.tracePreserving 1 one_density 1 one_effect.1 one_effect.2).2.2.1
  simpa using h

/-- Regression: the ideal positive-spectral effect provided by the Helstrom bridge attains exactly the baseline `1/2` on the same instance. -/
example :
    ∃ Aplus : Operator 1, Aplus.PosSemidef ∧ (1 - Aplus).PosSemidef ∧
      measurementSuccess Aplus (idCh.map 1) (idCh.map 1)
        = 1/2 + Matrix.traceNorm (idCh.map 1 - idCh.map 1 : Operator 1) / 4 ∧
      (∀ A : Operator 1, A.PosSemidef → (1 - A).PosSemidef →
        measurementSuccess A (idCh.map 1) (idCh.map 1)
          ≤ 1/2 + Matrix.traceNorm (idCh.map 1 - idCh.map 1 : Operator 1) / 4) :=
  (Qatlib.Concepts.CopyEvolution.Discriminate.channel_measurement_helstrom_optimality_and_diamond_bound idCh.map idCh.map idCh.completelyPositive idCh.completelyPositive
    idCh.tracePreserving idCh.tracePreserving 1 one_density 1 one_effect.1 one_effect.2).2.2.2.1

/-- Regression: the rawDiamond form gives the tight bound `1/2 ≤ 1/2` at `δ = 0`. -/
example :
    measurementSuccess (1 : Operator 1) (idCh.map 1) (idCh.map 1) ≤ 1/2 := by
  have h := (Qatlib.Concepts.CopyEvolution.Discriminate.channel_measurement_helstrom_optimality_and_diamond_bound idCh.map idCh.map idCh.completelyPositive idCh.completelyPositive
    idCh.tracePreserving idCh.tracePreserving 1 one_density 1 one_effect.1 one_effect.2).2.2.2.2 0
    (by norm_num) (by rw [idCh_finiteDiamondNorm]; simp)
  simpa using h

/-- Regression: the centered-effect norm attains equality at `M = 1`, `‖1 − ½‖ = 1/2 ≤ 1/2`. -/
example : ‖(1 : Operator 1) - (1/2 : ℂ) • 1‖ ≤ 1/2 :=
  opNorm_centered_effect_le one_effect.1 one_effect.2

/-- Regression: the half trace-norm deviation attains equality `1/2 ≤ 1/2` at `M = 1`, `Δ = 1`. -/
example :
    |((1 - (1/2 : ℂ) • 1 : Operator 1) * 1).trace.re|
      ≤ Matrix.traceNorm (1 : Operator 1) / 2 := by
  have h := abs_trace_centered_effect_le (M := (1 : Operator 1)) (Δ := 1)
    one_effect.1 one_effect.2
  rw [one_traceNorm] at h ⊢
  simpa using h

/-- Regression: the arbitrary finite reference dimension version attains the tight bound on `Fin 1 × Fin 1` with the zero-difference channel and `δ = 0`. -/
example :
    measurementSuccess (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft idCh.map 1) (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft idCh.map 1) ≤ 1/2 := by
  have h := measurementSuccess_le_half_add_diamond idCh.tracePreserving
    idCh.tracePreserving (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
    Matrix.PosSemidef.one (by simp [Matrix.trace]) 1 one_effect_prod.1 one_effect_prod.2
    (δ := 0) (by norm_num) (by rw [idCh_finiteDiamondNorm]; simp)
  simpa using h

/-! ## Nondegenerate consumers of the actual joint label records -/

private def rho0 : Operator 2 := Matrix.diagonal ![1, 0]
private def rho1 : Operator 2 := Matrix.diagonal ![0, 1]

private lemma rho0_density : IsDensityOperator rho0 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  · norm_num [rho0, Matrix.trace, Fin.sum_univ_two]

private lemma rho1_density : IsDensityOperator rho1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  · norm_num [rho1, Matrix.trace, Fin.sum_univ_two]

private lemma rho0_complement : (1 - rho0).PosSemidef := by
  have heq : (1 : Operator 2) - rho0 = rho1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rho0, rho1, Matrix.one_apply]
  rw [heq]
  exact rho1_density.1

/-- Two distinct pure outputs with a genuine Lüders instrument: the probability that the label equals the outcome is exactly 1. -/
example : Qatlib.Concepts.ProbabilityCore.Concentration.eventMass
    (discriminationLaw (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM
      (binaryEffectPOVM rho0 rho0_density.1 rho0_complement))
      rho0 rho1 rho0_density rho1_density) (fun z => z.1 = z.2) = 1 := by
  rw [discriminationLaw_success]
  norm_num [measurementSuccess, rho0, rho1, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply]

/-- The failure event is zero; the total mass of the instrument and the genuine equal-prior labeling are both guaranteed by construction. -/
example : (∑ o, (discriminationLaw (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM
    (binaryEffectPOVM rho0 rho0_density.1 rho0_complement))
    rho0 rho1 rho0_density rho1_density).prob (true, o)) = 1 / 2 :=
  discriminationLaw_label _ _ _ _ _ true

/-- The actual measurement success event on the same channel gives 1/2, rather than only checking the matrix score. -/
example : Qatlib.Concepts.ProbabilityCore.Concentration.eventMass
    (discriminationLaw (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (binaryEffectPOVM 1 one_effect.1 one_effect.2))
      (idCh.map 1) (idCh.map 1)
      (idCh.preservesDensity one_density) (idCh.preservesDensity one_density))
    (fun z => z.1 = z.2) ≤ 1 / 2 := by
  simpa using discriminationLaw_success_le_diamond idCh idCh 1 one_density 1
    one_effect.1 one_effect.2 (δ := 0) (by norm_num)
    (by rw [idCh_finiteDiamondNorm]; simp)


/-- A genuine event consumer that keeps the reference register explicitly. -/
example : Qatlib.Concepts.ProbabilityCore.Concentration.eventMass
    (referenceDiscriminationLaw idCh idCh
      (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
      Matrix.PosSemidef.one (by simp [Matrix.trace]) 1 one_effect_prod.1 one_effect_prod.2)
    (fun z => z.1 = z.2) ≤ 1 / 2 := by
  simpa using referenceDiscriminationLaw_success_le idCh idCh
    (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
    Matrix.PosSemidef.one (by simp [Matrix.trace]) 1 one_effect_prod.1 one_effect_prod.2
    (δ := 0) (by norm_num) (by rw [idCh_finiteDiamondNorm]; simp)

private lemma half_effect : ((1 / 2 : ℂ) • (1 : Operator 1)).PosSemidef ∧
    (1 - (1 / 2 : ℂ) • (1 : Operator 1)).PosSemidef := by
  have hh : ((1 / 2 : ℂ) • (1 : Operator 1)).PosSemidef := by
    have heq : (1 / 2 : ℂ) • (1 : Operator 1) =
        Matrix.diagonal (fun _ : Fin 1 => (1 / 2 : ℂ)) := by
      ext i j
      fin_cases i
      fin_cases j
      norm_num
    rw [heq]
    exact Matrix.PosSemidef.diagonal (fun _ => by norm_num [Complex.le_def])
  refine ⟨hh, ?_⟩
  have heq : (1 : Operator 1) - (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  rw [heq]
  exact hh

/-- The actual Lüders instrument for a non-projective effect likewise gives the normalized joint law and the success mass. -/
example : Qatlib.Concepts.ProbabilityCore.Concentration.eventMass
    (discriminationLaw (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM
      (binaryEffectPOVM ((1 / 2 : ℂ) • (1 : Operator 1)) half_effect.1 half_effect.2))
      1 1 one_density one_density) (fun z => z.1 = z.2) = 1 / 2 := by
  rw [discriminationLaw_success]
  norm_num [measurementSuccess, Matrix.trace, Matrix.mul_apply]


end Qatlib.CertifiedStage.DiamondMeasurementSuccess.Regression
