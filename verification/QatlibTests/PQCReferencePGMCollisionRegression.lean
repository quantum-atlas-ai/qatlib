/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ReferencePGMCollision
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum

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

/-! Literal binders and actual Born-instrument consumers of the new reference
PGM average bound. No computation of a matrix square root is assumed. -/

open Qatlib.Foundations.PureStateMath Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources
open scoped BigOperators

namespace QatlibTests.PQCReferencePGMCollisionRegression

/-- Original complete source consumer or boundary fixture for `source_contract_1`; original hypotheses are retained. -/
theorem source_contract_1 : ∀ (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : ℕ) (enc : Fin D → I → K) (p : FinDist (Fin D)),
    Function.Injective enc → ∀ χ : AddChar (J → K) ℂ,
    finiteHashAverage (fun M : Matrix I J K =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M enc p)))
        (outerProduct (fun x => pqcReferencePhaseEnsemble M enc p x χ)) (some χ)) ≤
      ((Fintype.card (J → K) : ℝ)-1) * ∑ x : Fin D, p.prob x ^ 2 := by
  exact @pqc_reference_pgm_average_failure

/-- Original complete source consumer or boundary fixture for `source_contract_2`; original hypotheses are retained. -/
theorem source_contract_2 : ∀ {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [Fintype J] [DecidableEq J] {D : ℕ}
    (M : Matrix I J K) (enc : Fin D → I → K) (p : FinDist (Fin D))
    (χ : AddChar (J → K) ℂ),
    let W := pqcReferencePhaseEnsemble M enc p
    let ρ := outerProduct (fun x => W x χ)
    let Jpgm := Instrument.ofPOVM (prettyGoodPOVM W)
    IsDensityOperator ρ ∧ instrumentProb Jpgm ρ none = 0 ∧
      (∀ η, instrumentProb Jpgm ρ (some η) =
        Complex.normSq ((ensembleGram W).sqrt.mat η χ)) ∧
      1-instrumentProb Jpgm ρ (some χ) ≤
        ∑ η ∈ Finset.univ.erase χ, Complex.normSq ((ensembleGram W).mat χ η) := by
  exact @pqc_reference_pgm_born_contract

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def fourCoefficients (x : Fin 4) (i : Fin 2) : ZMod 2 :=
  if i = 0 then (x.val % 2 : ℕ) else (x.val / 2 : ℕ)

/-- Original complete source consumer or boundary fixture for `four_coefficients_injective`; original hypotheses are retained. -/
theorem four_coefficients_injective : Function.Injective fourCoefficients := by decide

/-- Original complete source consumer or boundary fixture for `source_contract_3`; original hypotheses are retained. -/
theorem source_contract_3 : fourCoefficients 0 = (0 : Fin 2 → ZMod 2) := by decide

private noncomputable def uniformFour : FinDist (Fin 4) where
  prob _ := 1/4
  nonneg _ := by norm_num
  sum_one := by norm_num

/-- This is an actual instrument average with a bound strictly below one.
The full source includes the zero coefficient; the matrix average includes zero. -/
private theorem four_source_actual_pgm_failure (χ : AddChar (Unit → ZMod 2) ℂ) :
    finiteHashAverage (fun M : Matrix (Fin 2) Unit (ZMod 2) =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M fourCoefficients uniformFour)))
        (outerProduct (fun x => pqcReferencePhaseEnsemble M fourCoefficients uniformFour x χ)) (some χ)) ≤
      (1/4 : ℝ) := by
  have h := pqc_reference_pgm_average_failure (ZMod 2) (Fin 2) Unit 4
    fourCoefficients uniformFour four_coefficients_injective χ
  have hc : ((Fintype.card (Unit → ZMod 2) : ℝ)-1) *
      ∑ x : Fin 4, uniformFour.prob x ^ 2 = (1/4 : ℝ) := by
    norm_num [uniformFour, Fintype.card_fun]
  rw [hc] at h
  exact h

/-- Empty output coordinates give the literal zero failure bound. -/
private theorem empty_output_actual_pgm_failure (χ : AddChar (Empty → ZMod 2) ℂ) :
    finiteHashAverage (fun M : Matrix (Fin 2) Empty (ZMod 2) =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M fourCoefficients uniformFour)))
        (outerProduct (fun x => pqcReferencePhaseEnsemble M fourCoefficients uniformFour x χ)) (some χ)) ≤
      (0 : ℝ) := by
  have h := pqc_reference_pgm_average_failure (ZMod 2) (Fin 2) Empty 4
    fourCoefficients uniformFour four_coefficients_injective χ
  have hc : (Fintype.card (Empty → ZMod 2) : ℝ)-1 = 0 := by simp
  rw [hc, zero_mul] at h
  exact h

private noncomputable def sparseFour : FinDist (Fin 4) where
  prob x := if x.val < 2 then 1/2 else 0
  nonneg x := by split <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_succ]

/-- No full-support premise has been inserted into the Born consumer. -/
private theorem sparse_source_actual_pgm_failure (χ : AddChar (Unit → ZMod 2) ℂ) :
    finiteHashAverage (fun M : Matrix (Fin 2) Unit (ZMod 2) =>
      1-instrumentProb
        (Instrument.ofPOVM (prettyGoodPOVM (pqcReferencePhaseEnsemble M fourCoefficients sparseFour)))
        (outerProduct (fun x => pqcReferencePhaseEnsemble M fourCoefficients sparseFour x χ)) (some χ)) ≤
      (1/2 : ℝ) := by
  have h := pqc_reference_pgm_average_failure (ZMod 2) (Fin 2) Unit 4
    fourCoefficients sparseFour four_coefficients_injective χ
  have hc : ((Fintype.card (Unit → ZMod 2) : ℝ)-1) *
      ∑ x : Fin 4, sparseFour.prob x ^ 2 = (1/2 : ℝ) := by
    norm_num [sparseFour, Fintype.card_fun, Fin.sum_univ_succ]
  rw [hc] at h
  exact h

/-- Original complete source consumer or boundary fixture for `source_contract_4`; original hypotheses are retained. -/
private theorem source_contract_4 (M : Matrix (Fin 2) Unit (ZMod 2)) (χ : AddChar (Unit → ZMod 2) ℂ) :
    pqcReferencePhaseEnsemble M fourCoefficients sparseFour 2 χ = 0 := by
  simp [pqcReferencePhaseEnsemble, sparseFour]

/-- A zero matrix can have Gram row energy one, so the averaged quarter
budget must not be silently asserted pointwise. -/
private theorem zero_matrix_row_energy (χ : AddChar (Unit → ZMod 2) ℂ) :
    (∑ η ∈ Finset.univ.erase χ,
      Complex.normSq ((ensembleGram
        (pqcReferencePhaseEnsemble (0 : Matrix (Fin 2) Unit (ZMod 2))
          fourCoefficients uniformFour)).mat χ η)) = 1 := by
  classical
  simp_rw [pqc_reference_zero_matrix_gram, Complex.normSq_one]
  simp [AddChar.card_eq]

end QatlibTests.PQCReferencePGMCollisionRegression
