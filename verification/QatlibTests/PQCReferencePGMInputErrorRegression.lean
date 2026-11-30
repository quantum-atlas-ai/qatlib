/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ReferencePGMInputError
public import QatlibTests.PQCReferencePGMCollisionRegression

@[expose] public section


open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic

/-! Strict actual-density consumers of the same reference instrument.
The noisy example is physical replacement noise, with its density and
joint input budget proved rather than assumed as a success certificate. -/

open Qatlib.Foundations.PureStateMath Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources Matrix
open scoped BigOperators ComplexOrder Classical

namespace QatlibTests.PQCReferencePGMInputErrorRegression

/-- The trace norm of a positive semidefinite matrix is the real part of its
trace. -/
private theorem posSemidef_traceNorm_eq_re {I : Type} [Fintype I] {M : Matrix I I ℂ}
    (hM : M.PosSemidef) : Matrix.traceNorm M = (Matrix.trace M).re := by
  have hc : ((Matrix.traceNorm M : ℂ)) = Matrix.trace M := hM.traceNorm_eq_trace
  simpa using congrArg Complex.re hc


/-- Original complete source consumer or boundary fixture for `source_contract_1`; original hypotheses are retained. -/
theorem source_contract_1 : ∀ (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : ℕ) (enc : Fin D → I → K) (p : FinDist (Fin D)),
    Function.Injective enc → ∀ (χ : AddChar (J → K) ℂ)
      (ρ : Matrix I J K → Operator D),
    (∀ M, IsDensityOperator (ρ M)) →
    finiteHashAverage (fun M : Matrix I J K =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M enc p)))
        (ρ M) (some χ)) ≤
      ((Fintype.card (J → K) : ℝ)-1) * ∑ x : Fin D, p.prob x ^ 2 +
        finiteHashAverage (fun M : Matrix I J K =>
          Matrix.traceNorm (ρ M-outerProduct (fun x => pqcReferencePhaseEnsemble M enc p x χ))/2) := by
  exact @pqc_reference_pgm_perturbed_average_failure

/-- Original complete source consumer or boundary fixture for `source_contract_2`; original hypotheses are retained. -/
theorem source_contract_2 : ∀ (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : ℕ) (enc : Fin D → I → K) (p : FinDist (Fin D)),
    Function.Injective enc → ∀ (χ : AddChar (J → K) ℂ)
      (ρ : Matrix I J K → Operator D),
    (∀ M, IsDensityOperator (ρ M)) → ∀ η : ℝ,
    finiteHashAverage (fun M : Matrix I J K =>
      Matrix.traceNorm (ρ M-outerProduct (fun x => pqcReferencePhaseEnsemble M enc p x χ))/2) ≤ η →
    finiteHashAverage (fun M : Matrix I J K =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M enc p)))
        (ρ M) (some χ)) ≤
      ((Fintype.card (J → K) : ℝ)-1) * ∑ x : Fin D, p.prob x ^ 2 + η := by
  exact @pqc_reference_pgm_perturbed_budget

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private noncomputable def law : FinDist (Fin 4) where
  prob _ := 1/4
  nonneg _ := by norm_num
  sum_one := by norm_num

private abbrev Encoding := QatlibTests.PQCReferencePGMCollisionRegression.fourCoefficients

private noncomputable def ideal
    (M : Matrix (Fin 2) Unit (ZMod 2)) (χ : AddChar (Unit → ZMod 2) ℂ) : Operator 4 :=
  outerProduct (fun x => pqcReferencePhaseEnsemble M Encoding law x χ)

private noncomputable def replacement : Operator 4 := outerProduct (Ket (0 : Fin 4))

private noncomputable def noisy
    (M : Matrix (Fin 2) Unit (ZMod 2)) (χ : AddChar (Unit → ZMod 2) ℂ) : Operator 4 :=
  (15/16 : ℂ) • ideal M χ + (1/16 : ℂ) • replacement

/-- Original complete source consumer or boundary fixture for `ideal_density`; original hypotheses are retained. -/
private theorem ideal_density
    (M : Matrix (Fin 2) Unit (ZMod 2)) (χ : AddChar (Unit → ZMod 2) ℂ) :
    IsDensityOperator (ideal M χ) :=
  (pqc_reference_pgm_born_contract M Encoding law χ).1

/-- Original complete source consumer or boundary fixture for `replacement_density`; original hypotheses are retained. -/
private theorem replacement_density : IsDensityOperator replacement :=
  isDensityOperator_outerProduct (normalized_ket (0 : Fin 4))

/-- Original complete source consumer or boundary fixture for `noisy_density`; original hypotheses are retained. -/
private theorem noisy_density
    (M : Matrix (Fin 2) Unit (ZMod 2)) (χ : AddChar (Unit → ZMod 2) ℂ) :
    IsDensityOperator (noisy M χ) := by
  have hi := ideal_density M χ
  have hr := replacement_density
  have hfirst : (0 : ℂ) ≤ 15/16 := by
    have h : (0 : ℂ) ≤ ((15/16 : ℝ) : ℂ) :=
      RCLike.ofReal_nonneg.mpr (show (0 : ℝ) ≤ 15/16 by norm_num)
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using h
  have hsecond : (0 : ℂ) ≤ 1/16 := by
    have h : (0 : ℂ) ≤ ((1/16 : ℝ) : ℂ) :=
      RCLike.ofReal_nonneg.mpr (show (0 : ℝ) ≤ 1/16 by norm_num)
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h
  constructor
  · exact (hi.1.smul hfirst).add (hr.1.smul hsecond)
  · simp only [noisy, Matrix.trace_add, Matrix.trace_smul, hi.2, hr.2,
      smul_eq_mul, mul_one]
    norm_num

/-- Original complete source consumer or boundary fixture for `noisy_distance`; original hypotheses are retained. -/
private theorem noisy_distance
    (M : Matrix (Fin 2) Unit (ZMod 2)) (χ : AddChar (Unit → ZMod 2) ℂ) :
    Matrix.traceNorm (noisy M χ-ideal M χ)/2 ≤ (1/16 : ℝ) := by
  have hi := ideal_density M χ
  have hr := replacement_density
  have hi_norm : Matrix.traceNorm (ideal M χ) = 1 := by
    rw [posSemidef_traceNorm_eq_re hi.1, hi.2]
    rfl
  have hr_norm : Matrix.traceNorm replacement = 1 := by
    rw [posSemidef_traceNorm_eq_re hr.1, hr.2]
    rfl
  have hnorm : Matrix.traceNorm (replacement-ideal M χ) ≤ 2 := by
    have h := Matrix.traceNorm_add_le replacement (-(ideal M χ))
    rw [Matrix.traceNorm_neg, hr_norm, hi_norm] at h
    have h' : Matrix.traceNorm (replacement-ideal M χ) ≤ 1+1 := by
      simpa only [sub_eq_add_neg] using h
    linarith
  have heq : noisy M χ-ideal M χ = (1/16 : ℂ) • (replacement-ideal M χ) := by
    ext i j
    simp only [noisy, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq, Matrix.traceNorm_smul]
  have hscalar : ‖(1/16 : ℂ)‖ = (1/16 : ℝ) := by norm_num
  rw [hscalar]
  linarith

/-- Nonzero physical replacement noise is paid by its proved input distance,
on the same full matrix family and actual PGM as the ideal quarter consumer. -/
private theorem actual_replacement_noise_consumer (χ : AddChar (Unit → ZMod 2) ℂ) :
    finiteHashAverage (fun M : Matrix (Fin 2) Unit (ZMod 2) =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M Encoding law)))
        (noisy M χ) (some χ)) ≤ (5/16 : ℝ) := by
  have herror : finiteHashAverage (fun M : Matrix (Fin 2) Unit (ZMod 2) =>
      Matrix.traceNorm (noisy M χ-ideal M χ)/2) ≤ (1/16 : ℝ) := by
    have hcard : Fintype.card (Matrix (Fin 2) Unit (ZMod 2)) = 4 := by decide
    unfold finiteHashAverage
    calc
      _ ≤ (Fintype.card (Matrix (Fin 2) Unit (ZMod 2)) : ℝ)⁻¹ *
          ∑ _M : Matrix (Fin 2) Unit (ZMod 2), (1/16 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.sum_le_sum (fun M _ => noisy_distance M χ)
      _ = _ := by simp [hcard]
  have h := pqc_reference_pgm_perturbed_budget (ZMod 2) (Fin 2) Unit 4
    Encoding law QatlibTests.PQCReferencePGMCollisionRegression.four_coefficients_injective χ
    (fun M => noisy M χ) (fun M => noisy_density M χ) (1/16) herror
  have hconstant :
      ((Fintype.card (Unit → ZMod 2) : ℝ)-1) * ∑ x : Fin 4, law.prob x ^ 2 + 1/16 =
        (5/16 : ℝ) := by
    norm_num [law, Fintype.card_fun]
  rw [hconstant] at h
  exact h

end QatlibTests.PQCReferencePGMInputErrorRegression
