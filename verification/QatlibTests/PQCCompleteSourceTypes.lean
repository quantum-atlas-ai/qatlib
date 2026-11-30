/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.PositiveFourierMass
public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.PositiveSyndromeHash
public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ReferencePGMCollision
public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ReferencePGMInputError
public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ResidualEncoding
public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ResidualReadout
public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ResidualReadoutUpper
public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ResidualAnchor

@[expose] public section


open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
open Matrix Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ProbabilityCore.Concentration Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators ComplexConjugate ComplexOrder Classical

namespace QatlibTests.PQCCompleteSourceTypes.PositiveFourierMass
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Complete fixed-source statement for `pqc_mass_fourier_coefficient_fourier`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_mass_fourier_coefficient_fourier (w : G → ℝ) (χ : AddChar G ℂ) :
    fourier (fun x => (w x : ℂ)) χ =
      fourierScale G * pqcMassFourierCoefficient w χ := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_mass_fourier_coefficient_fourier w χ

/-- Complete fixed-source statement for `pqc_mass_fourier_inversion`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_mass_fourier_inversion (w : G → ℝ) (y : G) :
    (∑ χ : AddChar G ℂ, χ y * pqcMassFourierCoefficient w χ) =
      (Fintype.card G : ℂ) * (w y : ℂ) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_mass_fourier_inversion w y

/-- Complete fixed-source statement for `pqc_mass_fourier_coefficient_zero`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_mass_fourier_coefficient_zero (w : G → ℝ) (hsum : ∑ x, w x = 1) :
    pqcMassFourierCoefficient w 0 = 1 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_mass_fourier_coefficient_zero w hsum

/-- Complete fixed-source statement for `pqc_positive_fourier_mass_nonneg`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_positive_fourier_mass_nonneg
    (w : G → ℝ) (hsum : ∑ x, w x = 1) (hpos : pqcMassHasNonnegativeFourier w) :
    0 ≤ (Fintype.card G : ℝ) * w 0 - 1 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_positive_fourier_mass_nonneg w hsum hpos

/-- Complete fixed-source statement for `pqc_positive_fourier_mass_deviation`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_positive_fourier_mass_deviation
    (w : G → ℝ) (hsum : ∑ x, w x = 1) (hpos : pqcMassHasNonnegativeFourier w) (y : G) :
    |(Fintype.card G : ℝ) * w y - 1| ≤ (Fintype.card G : ℝ) * w 0 - 1 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_positive_fourier_mass_deviation w hsum hpos y

end QatlibTests.PQCCompleteSourceTypes.PositiveFourierMass

namespace QatlibTests.PQCCompleteSourceTypes.PositiveSyndromeHash
/-- Complete fixed-source statement for `pqc_linear_syndrome_mass_sum`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_linear_syndrome_mass_sum
    {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J K) (p : FinDist (I → K)) :
    ∑ y, pqcLinearSyndromeMass M p y = 1 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_linear_syndrome_mass_sum M p

/-- Complete fixed-source statement for `pqc_linear_syndrome_mass_nonneg`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_linear_syndrome_mass_nonneg
    {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J K) (p : FinDist (I → K)) (y : J → K) :
    0 ≤ pqcLinearSyndromeMass M p y := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_linear_syndrome_mass_nonneg M p y

/-- Complete fixed-source statement for `pqc_linear_syndrome_fourier_nonneg`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_linear_syndrome_fourier_nonneg
    {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J K) (p : FinDist (I → K))
    (hpos : pqcMassHasNonnegativeFourier p.prob) :
    pqcMassHasNonnegativeFourier (pqcLinearSyndromeMass M p) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_linear_syndrome_fourier_nonneg M p hpos

/-- Complete fixed-source statement for `pqc_linear_zero_excess_nonneg`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_linear_zero_excess_nonneg
    {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J K) (p : FinDist (I → K))
    (hpos : pqcMassHasNonnegativeFourier p.prob) :
    0 ≤ (Fintype.card (J → K) : ℝ)*pqcLinearSyndromeMass M p 0-1 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_linear_zero_excess_nonneg M p hpos

/-- Complete fixed-source statement for `pqc_linear_syndrome_uniform_deviation`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_linear_syndrome_uniform_deviation
    {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J K) (p : FinDist (I → K))
    (hpos : pqcMassHasNonnegativeFourier p.prob) (y : J → K) :
    |(Fintype.card (J → K) : ℝ)*pqcLinearSyndromeMass M p y-1| ≤
      (Fintype.card (J → K) : ℝ)*pqcLinearSyndromeMass M p 0-1 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_linear_syndrome_uniform_deviation M p hpos y

/-- Complete fixed-source statement for `pqc_linear_hash_surjective_of_excess_lt_one`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_linear_hash_surjective_of_excess_lt_one
    {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J K) (p : FinDist (I → K))
    (hpos : pqcMassHasNonnegativeFourier p.prob)
    (hsmall : (Fintype.card (J → K) : ℝ)*pqcLinearSyndromeMass M p 0-1 < 1) :
    Function.Surjective (finiteLinearMatrixHash M) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_linear_hash_surjective_of_excess_lt_one M p hpos hsmall

/-- Complete fixed-source statement for `pqc_linear_zero_excess_average`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_linear_zero_excess_average
    (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : FinDist (I → K)) :
    finiteHashAverage (fun M : Matrix I J K =>
      (Fintype.card (J → K) : ℝ) * pqcLinearSyndromeMass M p 0 - 1) =
      ((Fintype.card (J → K) : ℝ)-1) * p.prob 0 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_linear_zero_excess_average K I J p

/-- Complete fixed-source statement for `pqc_positive_linear_hash_flatness_probability`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_positive_linear_hash_flatness_probability
    (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : FinDist (I → K)) (hpos : pqcMassHasNonnegativeFourier p.prob)
    (ε : ℝ) (hε : 0 < ε) :
    finiteHashAverage (fun M : Matrix I J K =>
      if ∃ y : J → K, ε < |(Fintype.card (J → K) : ℝ)*pqcLinearSyndromeMass M p y-1|
      then 1 else 0) ≤
        (((Fintype.card (J → K) : ℝ)-1)*p.prob 0)/ε := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_positive_linear_hash_flatness_probability K I J p hpos ε hε

end QatlibTests.PQCCompleteSourceTypes.PositiveSyndromeHash

namespace QatlibTests.PQCCompleteSourceTypes.ReferencePGMCollision
/-- Complete fixed-source statement for `pqc_reference_phase_normalized`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_reference_phase_normalized
    {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]
    {D : ℕ} (M : Matrix I J K) (enc : Fin D → I → K) (p : FinDist (Fin D))
    (χ : AddChar (J → K) ℂ) :
    Normalized (fun x => pqcReferencePhaseEnsemble M enc p x χ) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_reference_phase_normalized M enc p χ

section Phase
variable {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq J] {D : ℕ}

end Phase

/-- Complete fixed-source statement for `pqc_reference_zero_matrix_gram`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_reference_zero_matrix_gram
    {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [Fintype J] [DecidableEq J] {D : ℕ}
    (enc : Fin D → I → K) (p : FinDist (Fin D))
    (χ η : AddChar (J → K) ℂ) :
    (ensembleGram (pqcReferencePhaseEnsemble (0 : Matrix I J K) enc p)).mat χ η = 1 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_reference_zero_matrix_gram enc p χ η

/-- Complete fixed-source statement for `pqc_reference_pgm_born_contract`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_reference_pgm_born_contract
    {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [Fintype J] [DecidableEq J] {D : ℕ}
    (M : Matrix I J K) (enc : Fin D → I → K) (p : FinDist (Fin D))
    (χ : AddChar (J → K) ℂ) :
    let W := pqcReferencePhaseEnsemble M enc p
    let ρ := outerProduct (fun x => W x χ)
    let Jpgm := Instrument.ofPOVM (prettyGoodPOVM W)
    IsDensityOperator ρ ∧ instrumentProb Jpgm ρ none = 0 ∧
      (∀ η, instrumentProb Jpgm ρ (some η) =
        Complex.normSq ((ensembleGram W).sqrt.mat η χ)) ∧
      1-instrumentProb Jpgm ρ (some χ) ≤
        ∑ η ∈ Finset.univ.erase χ, Complex.normSq ((ensembleGram W).mat χ η) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_reference_pgm_born_contract M enc p χ

/-- Complete fixed-source statement for `pqc_reference_pgm_average_failure`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_reference_pgm_average_failure
    (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : ℕ) (enc : Fin D → I → K) (p : FinDist (Fin D))
    (hinj : Function.Injective enc) (χ : AddChar (J → K) ℂ) :
    finiteHashAverage (fun M : Matrix I J K =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M enc p)))
        (outerProduct (fun x => pqcReferencePhaseEnsemble M enc p x χ)) (some χ)) ≤
      ((Fintype.card (J → K) : ℝ)-1) * ∑ x : Fin D, p.prob x ^ 2 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_reference_pgm_average_failure K I J D enc p hinj χ

end QatlibTests.PQCCompleteSourceTypes.ReferencePGMCollision

namespace QatlibTests.PQCCompleteSourceTypes.ReferencePGMInputError
/-- Complete fixed-source statement for `pqc_reference_pgm_perturbed_average_failure`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_reference_pgm_perturbed_average_failure
    (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : ℕ) (enc : Fin D → I → K) (p : FinDist (Fin D))
    (hinj : Function.Injective enc) (χ : AddChar (J → K) ℂ)
    (ρ : Matrix I J K → Operator D) (hρ : ∀ M, IsDensityOperator (ρ M)) :
    finiteHashAverage (fun M : Matrix I J K =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M enc p)))
        (ρ M) (some χ)) ≤
      ((Fintype.card (J → K) : ℝ)-1) * ∑ x : Fin D, p.prob x ^ 2 +
        finiteHashAverage (fun M : Matrix I J K =>
          Matrix.traceNorm (ρ M-outerProduct (fun x => pqcReferencePhaseEnsemble M enc p x χ))/2) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_reference_pgm_perturbed_average_failure K I J D enc p hinj χ ρ hρ

/-- Complete fixed-source statement for `pqc_reference_pgm_perturbed_budget`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_reference_pgm_perturbed_budget
    (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : ℕ) (enc : Fin D → I → K) (p : FinDist (Fin D))
    (hinj : Function.Injective enc) (χ : AddChar (J → K) ℂ)
    (ρ : Matrix I J K → Operator D) (hρ : ∀ M, IsDensityOperator (ρ M))
    (η : ℝ)
    (herror : finiteHashAverage (fun M : Matrix I J K =>
      Matrix.traceNorm (ρ M-outerProduct (fun x => pqcReferencePhaseEnsemble M enc p x χ))/2) ≤ η) :
    finiteHashAverage (fun M : Matrix I J K =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M enc p)))
        (ρ M) (some χ)) ≤
      ((Fintype.card (J → K) : ℝ)-1) * ∑ x : Fin D, p.prob x ^ 2 + η := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_reference_pgm_perturbed_budget K I J D enc p hinj χ ρ hρ η herror

end QatlibTests.PQCCompleteSourceTypes.ReferencePGMInputError

namespace QatlibTests.PQCCompleteSourceTypes.ResidualEncoding
variable {K L : Type} [AddGroup K]

/-- Complete fixed-source statement for `pqc_residual_recover_encode`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_recover_encode (f : K → L) (guess : L → K) (k : K) :
    pqcResidualRecover guess (pqcResidualEncode f guess k) = k := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_recover_encode f guess k

/-- Complete fixed-source statement for `pqc_residual_encode_injective`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_encode_injective (f : K → L) (guess : L → K) :
    Function.Injective (pqcResidualEncode f guess) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_encode_injective f guess

/-- Complete fixed-source statement for `pqc_residual_zero_iff`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_zero_iff (f : K → L) (guess : L → K) (k : K) :
    (pqcResidualEncode f guess k).2 = 0 ↔ guess (f k) = k := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_zero_iff f guess k

section Finite
variable [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- Complete fixed-source statement for `pqc_residual_frame_isometry`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_frame_isometry (f : K → L) (guess : L → K) :
    (pqcResidualFrame f guess).Isometry := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_frame_isometry f guess

/-- Complete fixed-source statement for `pqc_residual_state_normalized`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_state_normalized (f : K → L) (guess : L → K)
    (ψ : QState K) (hψ : Normalized ψ) : Normalized (pqcResidualState f guess ψ) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_state_normalized f guess ψ hψ

omit [Fintype L] in
/-- Complete fixed-source statement for `pqc_residual_state_apply_image`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_state_apply_image (f : K → L) (guess : L → K)
    (ψ : QState K) (k : K) :
    pqcResidualState f guess ψ (pqcResidualEncode f guess k) = ψ k := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_state_apply_image f guess ψ k

omit [Fintype L] in
/-- Complete fixed-source statement for `pqc_residual_state_apply_zero`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_state_apply_zero (f : K → L) (guess : L → K)
    (ψ : QState K) (l : L) :
    pqcResidualState f guess ψ (l,0) =
      if f (guess l) = l then ψ (guess l) else 0 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_state_apply_zero f guess ψ l

/-- Complete fixed-source statement for `pqc_residual_zero_born_mass`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_zero_born_mass (f : K → L) (guess : L → K)
    (ψ : QState K) :
    MarginalProbRight (pqcResidualState f guess ψ) {0} =
      ∑ l : L, if f (guess l) = l then BornProb ψ (guess l) else 0 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_zero_born_mass f guess ψ

end Finite

end QatlibTests.PQCCompleteSourceTypes.ResidualEncoding

namespace QatlibTests.PQCCompleteSourceTypes.ResidualReadout
variable {K G C : Type} [AddGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C]

omit [AddGroup K] [AddCommGroup G] in
/-- Complete fixed-source statement for `pqc_residual_correct_mass_labels`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_correct_mass_labels (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C) :
    pqcResidualCorrectMass f guess ψ kept =
      ∑ c ∈ kept, ∑ y : G,
        if f (guess (y,c)) = (y,c) then BornProb ψ (guess (y,c)) else 0 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_correct_mass_labels f guess ψ kept

omit [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_fourier_amplitude`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_fourier_amplitude (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (amp : C → ℂ) (η : AddChar G ℂ)
    (hflat : ∀ k, (f k).2 ∈ kept → ψ k = amp (f k).2 * η (f k).1)
    (c : C) (hc : c ∈ kept) :
    pqcResidualFourierState f guess ψ (η,(c,0)) =
      fourierScale G * amp c *
        (pqcResidualGoodLabels f guess c).card := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_fourier_amplitude f guess ψ kept amp η hflat c hc

omit [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_fourier_good_born`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_fourier_good_born (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (amp : C → ℂ) (η : AddChar G ℂ)
    (hflat : ∀ k, (f k).2 ∈ kept → ψ k = amp (f k).2 * η (f k).1)
    (c : C) (hc : c ∈ kept) :
    BornProb (pqcResidualFourierState f guess ψ) (η,(c,0)) =
      (Fintype.card G : ℝ)⁻¹ * ‖amp c‖ ^ 2 *
        ((pqcResidualGoodLabels f guess c).card : ℝ) ^ 2 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_fourier_good_born f guess ψ kept amp η hflat c hc

omit [AddGroup K] in
/-- Complete fixed-source statement for `pqc_residual_correct_mass_flat`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_correct_mass_flat (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (amp : C → ℂ) (η : AddChar G ℂ)
    (hflat : ∀ k, (f k).2 ∈ kept → ψ k = amp (f k).2 * η (f k).1) :
    pqcResidualCorrectMass f guess ψ kept =
      ∑ c ∈ kept, ‖amp c‖ ^ 2 * (pqcResidualGoodLabels f guess c).card := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_correct_mass_flat f guess ψ kept amp η hflat

omit [AddGroup K] [DecidableEq K] [DecidableEq G] [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_accepted_mass_flat`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_accepted_mass_flat (f : K → G × C)
    (ψ : QState K) (kept : Finset C) (amp : C → ℂ) (η : AddChar G ℂ)
    (hflat : ∀ k, (f k).2 ∈ kept → ψ k = amp (f k).2 * η (f k).1)
    (ell : ℕ) (hcard : ∀ c ∈ kept, (Finset.univ.filter fun k => (f k).2 = c).card = ell) :
    pqcResidualAcceptedMass f ψ kept = (ell : ℝ) * ∑ c ∈ kept, ‖amp c‖ ^ 2 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_accepted_mass_flat f ψ kept amp η hflat ell hcard

omit [AddGroup K] [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_accepted_mass_le_one`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_accepted_mass_le_one (f : K → G × C)
    (ψ : QState K) (kept : Finset C) (hψ : Normalized ψ) :
    pqcResidualAcceptedMass f ψ kept ≤ 1 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_accepted_mass_le_one f ψ kept hψ

/-- Complete fixed-source statement for `pqc_residual_fourier_state_normalized`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_fourier_state_normalized (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (hψ : Normalized ψ) :
    Normalized (pqcResidualFourierState f guess ψ) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_fourier_state_normalized f guess ψ hψ

omit [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_good_readout_formula`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_good_readout_formula (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (amp : C → ℂ) (η : AddChar G ℂ)
    (hflat : ∀ k, (f k).2 ∈ kept → ψ k = amp (f k).2 * η (f k).1) :
    pqcResidualGoodReadoutMass f guess ψ kept η =
      (Fintype.card G : ℝ)⁻¹ * ∑ c ∈ kept,
        ‖amp c‖ ^ 2 * ((pqcResidualGoodLabels f guess c).card : ℝ) ^ 2 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_good_readout_formula f guess ψ kept amp η hflat

/-- Complete fixed-source statement for `pqc_residual_good_readout_le_marginal`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_good_readout_le_marginal (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (η : AddChar G ℂ) :
    pqcResidualGoodReadoutMass f guess ψ kept η ≤
      MarginalProbLeft (pqcResidualFourierState f guess ψ) {η} := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_good_readout_le_marginal f guess ψ kept η

/-- Complete fixed-source statement for `pqc_residual_good_readout_le_accepted`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_good_readout_le_accepted (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (η : AddChar G ℂ) :
    pqcResidualGoodReadoutMass f guess ψ kept η ≤
      pqcResidualAcceptedReadoutMass f guess ψ kept η := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_good_readout_le_accepted f guess ψ kept η

/-- Complete fixed-source statement for `pqc_residual_fourier_recall_lower`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_fourier_recall_lower (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (amp : C → ℂ) (η : AddChar G ℂ)
    (hψ : Normalized ψ)
    (hflat : ∀ k, (f k).2 ∈ kept → ψ k = amp (f k).2 * η (f k).1)
    (ell : ℕ) (hcard : ∀ c ∈ kept, (Finset.univ.filter fun k => (f k).2 = c).card = ell) :
    (ell : ℝ) / Fintype.card G * (pqcResidualCorrectMass f guess ψ kept)^2 ≤
      pqcResidualAcceptedReadoutMass f guess ψ kept η := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_fourier_recall_lower f guess ψ kept amp η hψ hflat ell hcard

end QatlibTests.PQCCompleteSourceTypes.ResidualReadout

namespace QatlibTests.PQCCompleteSourceTypes.ResidualReadoutUpper
variable {K G C : Type} [AddGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C]

omit [AddCommGroup G] [Fintype G] [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_state_apply_recover`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_state_apply_recover (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (l : G × C) (r : K) :
    pqcResidualState f guess ψ (l,r) =
      if f (r+guess l) = l then ψ (r+guess l) else 0 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_state_apply_recover f guess ψ l r

omit [AddCommGroup G] [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_code_mass`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_code_mass (f : K → G × C) (guess : G × C → K)
    (ψ : QState K) (c : C) :
    (∑ r : K, ∑ y : G, BornProb (pqcResidualState f guess ψ) ((y,c),r)) =
      ∑ k : K, if (f k).2 = c then BornProb ψ k else 0 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_code_mass f guess ψ c

omit [AddGroup K] [AddCommGroup G] in
/-- Complete fixed-source statement for `pqc_residual_correct_mass_born_flat`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_correct_mass_born_flat (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C) (amp : C → ℝ)
    (hflat : ∀ k, (f k).2 ∈ kept → BornProb ψ k = (amp (f k).2)^2) :
    pqcResidualCorrectMass f guess ψ kept =
      ∑ c ∈ kept, (amp c)^2 * (pqcResidualGoodLabels f guess c).card := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_correct_mass_born_flat f guess ψ kept amp hflat

/-- Complete fixed-source statement for `pqc_residual_passing_readout_upper`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_passing_readout_upper (f : K → G × C) (guess : G × C → K)
    (ψ : QState K) (kept : Finset C) (amp : C → ℝ) (η : AddChar G ℂ)
    (hflat : ∀ k, (f k).2 ∈ kept → BornProb ψ k = (amp (f k).2)^2)
    (ell : ℕ) (hcard : ∀ c ∈ kept, (Finset.univ.filter fun k => (f k).2 = c).card = ell)
    (hvalid : ∀ y c, c ∈ kept → f (guess (y,c)) = (y,c) ∨ guess (y,c) = 0) :
    pqcResidualAcceptedReadoutMass f guess (pqcResidualPassingSource f guess ψ) kept η ≤
      (ell : ℝ)/Fintype.card G * pqcResidualCorrectMass f guess ψ kept := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_passing_readout_upper f guess ψ kept amp η hflat ell hcard hvalid

omit [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_fallback_readout_upper`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_fallback_readout_upper (f : K → G × C) (guess : G × C → K)
    (ψ : QState K) (kept : Finset C) (η : AddChar G ℂ) (hzero : (f 0).2 ∉ kept) :
    pqcResidualAcceptedReadoutMass f guess (pqcResidualFallbackSource f guess ψ) kept η ≤
      (pqcResidualAcceptedMass f ψ kept-pqcResidualCorrectMass f guess ψ kept)/Fintype.card G := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_fallback_readout_upper f guess ψ kept η hzero

omit [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_readout_split_upper`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_readout_split_upper (f : K → G × C) (guess : G × C → K)
    (ψ : QState K) (kept : Finset C) (η : AddChar G ℂ) :
    pqcResidualAcceptedReadoutMass f guess ψ kept η ≤
      2*(pqcResidualAcceptedReadoutMass f guess (pqcResidualPassingSource f guess ψ) kept η+
        pqcResidualAcceptedReadoutMass f guess (pqcResidualFallbackSource f guess ψ) kept η) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_readout_split_upper f guess ψ kept η

/-- Complete fixed-source statement for `pqc_residual_fourier_valid_or_zero_upper`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_fourier_valid_or_zero_upper (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C) (amp : C → ℝ)
    (η : AddChar G ℂ) (ell : ℕ)
    (hflat : ∀ k, (f k).2 ∈ kept → BornProb ψ k = (amp (f k).2)^2)
    (hcard : ∀ c ∈ kept, (Finset.univ.filter fun k => (f k).2 = c).card = ell)
    (hzero : (f 0).2 ∉ kept)
    (hvalid : ∀ y c, c ∈ kept → f (guess (y,c)) = (y,c) ∨ guess (y,c) = 0) :
    pqcResidualAcceptedReadoutMass f guess ψ kept η ≤
      2*((ell : ℝ)/Fintype.card G * pqcResidualCorrectMass f guess ψ kept+
        (pqcResidualAcceptedMass f ψ kept-pqcResidualCorrectMass f guess ψ kept)/Fintype.card G) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_fourier_valid_or_zero_upper f guess ψ kept amp η ell hflat hcard hzero hvalid

end QatlibTests.PQCCompleteSourceTypes.ResidualReadoutUpper

namespace QatlibTests.PQCCompleteSourceTypes.ResidualAnchor
variable {K G C : Type} [AddGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C]

omit [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_arbitrary_row_readout_bound`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_arbitrary_row_readout_bound (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (η : AddChar G ℂ) (c : C) (r : K) :
    BornProb (pqcResidualFourierState f guess ψ) (η,(c,r)) ≤
      (Fintype.card G : ℝ)⁻¹ * ((pqcResidualRowLabels f guess c r).card : ℝ) *
        ∑ y : G, BornProb (pqcResidualState f guess ψ) ((y,c),r) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_arbitrary_row_readout_bound f guess ψ η c r

/-- Complete fixed-source statement for `pqc_residual_arbitrary_readout_moment`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_arbitrary_readout_moment (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C) (η : AddChar G ℂ) :
    (pqcResidualAcceptedReadoutMass f guess ψ kept η)^2 ≤
      (Fintype.card G : ℝ)⁻¹ * pqcResidualAcceptedMass f ψ kept *
        (∑ c ∈ kept, ∑ r : K, ((pqcResidualRowLabels f guess c r).card : ℝ) *
          BornProb (pqcResidualFourierState f guess ψ) (η,(c,r))) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_arbitrary_readout_moment f guess ψ kept η

end QatlibTests.PQCCompleteSourceTypes.ResidualAnchor

namespace QatlibTests.PQCCompleteSourceTypes.ResidualAnchor
variable {K G C J : Type} [AddGroup K] [DecidableEq K]
  [AddCommGroup G] [DecidableEq G] [DecidableEq C]

omit [DecidableEq K] [AddCommGroup G] in
/-- Complete fixed-source statement for `pqc_residual_anchor_valid_or_zero`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_valid_or_zero (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K) (j : J) (l : G × C) :
    f (pqcResidualAnchorGuess f guess anchor j l) = l ∨
      pqcResidualAnchorGuess f guess anchor j l = 0 := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_valid_or_zero f guess anchor j l

variable [Fintype K] [Fintype G] [Fintype C]

omit [AddCommGroup G] [Fintype G] [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_anchor_state_zero_eq`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_state_zero_eq (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K) (j : J)
    (ψ : QState K) (kept : Finset C) (hzero : (f 0).2 ∉ kept)
    (c : C) (hc : c ∈ kept) (y : G) :
    pqcResidualState f (pqcResidualAnchorGuess f guess anchor j) ψ ((y,c),0) =
      pqcResidualState f guess ψ ((y,c),pqcResidualAnchorOffset f guess anchor j c) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_state_zero_eq f guess anchor j ψ kept hzero c hc y

omit [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_anchor_fourier_zero_eq`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_fourier_zero_eq (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K) (j : J)
    (ψ : QState K) (kept : Finset C) (hzero : (f 0).2 ∉ kept)
    (c : C) (hc : c ∈ kept) (η : AddChar G ℂ) :
    pqcResidualFourierState f (pqcResidualAnchorGuess f guess anchor j) ψ (η,(c,0)) =
      pqcResidualFourierState f guess ψ
        (η,(c,pqcResidualAnchorOffset f guess anchor j c)) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_fourier_zero_eq f guess anchor j ψ kept hzero c hc η

omit [Fintype C] in
/-- Complete fixed-source statement for `pqc_residual_anchor_born_zero_eq`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_born_zero_eq (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K) (j : J)
    (ψ : QState K) (kept : Finset C) (hzero : (f 0).2 ∉ kept)
    (c : C) (hc : c ∈ kept) (η : AddChar G ℂ) :
    BornProb (pqcResidualFourierState f (pqcResidualAnchorGuess f guess anchor j) ψ)
      (η,(c,0)) =
      BornProb (pqcResidualFourierState f guess ψ)
        (η,(c,pqcResidualAnchorOffset f guess anchor j c)) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_born_zero_eq f guess anchor j ψ kept hzero c hc η

variable [Fintype J] [DecidableEq J]

omit [Fintype C] [Fintype J] [DecidableEq J] in
/-- Complete fixed-source statement for `pqc_residual_anchor_good_readout_measure`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_good_readout_measure (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K) (j : J)
    (ψ : QState K) (kept : Finset C) (η : AddChar G ℂ) :
    pqcResidualAnchorGoodReadout f guess anchor j ψ kept η =
      MeasureProb (pqcResidualFourierState f (pqcResidualAnchorGuess f guess anchor j) ψ)
        ({η} ×ˢ (kept ×ˢ {0})) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_good_readout_measure f guess anchor j ψ kept η

omit [Fintype C] [DecidableEq J] in
/-- Complete fixed-source statement for `pqc_residual_anchor_mean_good_readout_count`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_mean_good_readout_count (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K)
    (ψ : QState K) (kept : Finset C) (hzero : (f 0).2 ∉ kept)
    (η : AddChar G ℂ) :
    pqcResidualAnchorMeanGoodReadout f guess anchor ψ kept η =
      (Fintype.card J : ℝ)⁻¹ * ∑ c ∈ kept, ∑ r : K,
        ((Finset.univ.filter fun j : J =>
          pqcResidualAnchorOffset f guess anchor j c = r).card : ℝ) *
        BornProb (pqcResidualFourierState f guess ψ) (η,(c,r)) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_mean_good_readout_count f guess anchor ψ kept hzero η

omit [Fintype C] [AddCommGroup G] [Fintype K] [DecidableEq J] in
/-- Complete fixed-source statement for `pqc_residual_anchor_offset_count`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_offset_count (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K) (c : C) (r : K)
    (hcode : ∀ j, (f (anchor c j)).2 = c)
    (hinj : Function.Injective (anchor c))
    (hcover : ∀ k, (f k).2 = c → ∃ j, anchor c j = k) :
    (Finset.univ.filter fun j : J =>
      pqcResidualAnchorOffset f guess anchor j c = r).card =
    (Finset.univ.filter fun y : G => f (r + guess (y,c)) = (y,c)).card := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_offset_count f guess anchor c r hcode hinj hcover

omit [Fintype C] [DecidableEq J] in
/-- Complete fixed-source statement for `pqc_residual_anchor_mean_good_readout_rows`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_mean_good_readout_rows (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K)
    (ψ : QState K) (kept : Finset C) (hzero : (f 0).2 ∉ kept)
    (hcode : ∀ c ∈ kept, ∀ j, (f (anchor c j)).2 = c)
    (hinj : ∀ c ∈ kept, Function.Injective (anchor c))
    (hcover : ∀ c ∈ kept, ∀ k, (f k).2 = c → ∃ j, anchor c j = k)
    (η : AddChar G ℂ) :
    pqcResidualAnchorMeanGoodReadout f guess anchor ψ kept η =
      (Fintype.card J : ℝ)⁻¹ * ∑ c ∈ kept, ∑ r : K,
        ((Finset.univ.filter fun y : G =>
          f (r + guess (y,c)) = (y,c)).card : ℝ) *
        BornProb (pqcResidualFourierState f guess ψ) (η,(c,r)) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_mean_good_readout_rows f guess anchor ψ kept hzero hcode hinj hcover η

end QatlibTests.PQCCompleteSourceTypes.ResidualAnchor

namespace QatlibTests.PQCCompleteSourceTypes.ResidualAnchor
variable {K G C J : Type} [AddGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype C] [DecidableEq C]
  [Fintype J] [DecidableEq J] [Nonempty J]

omit [DecidableEq J] in
/-- Complete fixed-source statement for `pqc_residual_anchor_readout_conversion`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_readout_conversion (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K)
    (ψ : QState K) (kept : Finset C) (hzero : (f 0).2 ∉ kept)
    (hcode : ∀ c ∈ kept, ∀ j, (f (anchor c j)).2 = c)
    (hinj : ∀ c ∈ kept, Function.Injective (anchor c))
    (hcover : ∀ c ∈ kept, ∀ k, (f k).2 = c → ∃ j, anchor c j = k)
    (η : AddChar G ℂ) :
    (pqcResidualAcceptedReadoutMass f guess ψ kept η)^2 ≤
      ((Fintype.card J : ℝ)/(Fintype.card G : ℝ)) *
        pqcResidualAcceptedMass f ψ kept *
        pqcResidualAnchorMeanGoodReadout f guess anchor ψ kept η := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_readout_conversion f guess anchor ψ kept hzero hcode hinj hcover η

end QatlibTests.PQCCompleteSourceTypes.ResidualAnchor

namespace QatlibTests.PQCCompleteSourceTypes.ResidualAnchor
variable {K G C J : Type} [AddGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C] [Fintype J]

omit [AddCommGroup G] in
/-- Complete fixed-source statement for `pqc_residual_correct_mass_zero_rows`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_correct_mass_zero_rows (f : K → G × C)
    (guess : G × C → K) (ψ : QState K) (kept : Finset C) :
    pqcResidualCorrectMass f guess ψ kept =
      ∑ c ∈ kept, ∑ y : G, BornProb (pqcResidualState f guess ψ) ((y,c),0) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_correct_mass_zero_rows f guess ψ kept

omit [AddCommGroup G] in
/-- Complete fixed-source statement for `pqc_residual_anchor_mean_correct_rows`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_mean_correct_rows (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K)
    (ψ : QState K) (kept : Finset C) (hzero : (f 0).2 ∉ kept)
    (hcode : ∀ c ∈ kept, ∀ j, (f (anchor c j)).2 = c)
    (hinj : ∀ c ∈ kept, Function.Injective (anchor c))
    (hcover : ∀ c ∈ kept, ∀ k, (f k).2 = c → ∃ j, anchor c j = k) :
    (Fintype.card J : ℝ)⁻¹ * ∑ j : J,
      pqcResidualCorrectMass f (pqcResidualAnchorGuess f guess anchor j) ψ kept =
    (Fintype.card J : ℝ)⁻¹ * ∑ c ∈ kept, ∑ r : K,
      ((pqcResidualRowLabels f guess c r).card : ℝ) *
        ∑ y : G, BornProb (pqcResidualState f guess ψ) ((y,c),r) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_mean_correct_rows f guess anchor ψ kept hzero hcode hinj hcover

/-- Complete fixed-source statement for `pqc_residual_anchor_readout_le_mean_correct`, including its original variable scopes and omitted instances. -/
theorem complete_pqc_residual_anchor_readout_le_mean_correct [Nonempty J] (f : K → G × C)
    (guess : G × C → K) (anchor : C → J → K)
    (ψ : QState K) (kept : Finset C) (hzero : (f 0).2 ∉ kept)
    (hcode : ∀ c ∈ kept, ∀ j, (f (anchor c j)).2 = c)
    (hinj : ∀ c ∈ kept, Function.Injective (anchor c))
    (hcover : ∀ c ∈ kept, ∀ k, (f k).2 = c → ∃ j, anchor c j = k)
    (η : AddChar G ℂ) :
    pqcResidualAcceptedReadoutMass f guess ψ kept η ≤
      ((Fintype.card J : ℝ)/(Fintype.card G : ℝ)) *
        ((Fintype.card J : ℝ)⁻¹ * ∑ j : J,
          pqcResidualCorrectMass f (pqcResidualAnchorGuess f guess anchor j) ψ kept) := by
  exact Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.pqc_residual_anchor_readout_le_mean_correct f guess anchor ψ kept hzero hcode hinj hcover η

end QatlibTests.PQCCompleteSourceTypes.ResidualAnchor
