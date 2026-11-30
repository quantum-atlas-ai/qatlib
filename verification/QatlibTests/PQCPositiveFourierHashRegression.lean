/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.PositiveSyndromeHash
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum

@[expose] public section


set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! Literal interfaces and actual finite hash consumers. The nonflat source
has a positive spectrum; the separate point source disproves dropping it. -/

open Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic
open scoped BigOperators ComplexConjugate Classical

namespace QatlibTests.PQCPositiveFourierHashRegression

/-- Original complete source consumer or boundary fixture for `source_contract_1`; original hypotheses are retained. -/
theorem source_contract_1 : ∀ (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : FinDist (I → K)),
    finiteHashAverage (fun M : Matrix I J K =>
      (Fintype.card (J → K) : ℝ)*pqcLinearSyndromeMass M p 0-1) =
      ((Fintype.card (J → K) : ℝ)-1)*p.prob 0 := by
  exact @pqc_linear_zero_excess_average

/-- Original complete source consumer or boundary fixture for `source_contract_2`; original hypotheses are retained. -/
theorem source_contract_2 : ∀ (K I J : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : FinDist (I → K)), pqcMassHasNonnegativeFourier p.prob →
    ∀ ε : ℝ, 0 < ε →
    finiteHashAverage (fun M : Matrix I J K =>
      if ∃ y : J → K, ε < |(Fintype.card (J → K) : ℝ)*pqcLinearSyndromeMass M p y-1|
      then 1 else 0) ≤ (((Fintype.card (J → K) : ℝ)-1)*p.prob 0)/ε := by
  exact @pqc_positive_linear_hash_flatness_probability

/-- Original complete source consumer or boundary fixture for `source_contract_3`; original hypotheses are retained. -/
theorem source_contract_3 : ∀ {G : Type*} [AddCommGroup G] [Fintype G] (w : G → ℝ),
    (∑ x, w x = 1) → pqcMassHasNonnegativeFourier w → ∀ y,
    |(Fintype.card G : ℝ)*w y-1| ≤ (Fintype.card G : ℝ)*w 0-1 := by
  exact @pqc_positive_fourier_mass_deviation

/-- Original complete source consumer or boundary fixture for `source_contract_4`; original hypotheses are retained. -/
theorem source_contract_4 : ∀ {K I J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J K) (p : FinDist (I → K)),
    pqcMassHasNonnegativeFourier p.prob →
    (Fintype.card (J → K) : ℝ)*pqcLinearSyndromeMass M p 0-1 < 1 →
    Function.Surjective (finiteLinearMatrixHash M) := by
  exact @pqc_linear_hash_surjective_of_excess_lt_one

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private noncomputable def spikeUniformFour : FinDist (Fin 2 → ZMod 2) where
  prob v := (if v = 0 then 1/4 else 0) + 3/16
  nonneg v := by split <;> norm_num
  sum_one := by
    rw [Finset.sum_add_distrib]
    norm_num [Fintype.card_fun]

/-- Original complete source consumer or boundary fixture for `spike_positive`; original hypotheses are retained. -/
private theorem spike_positive : pqcMassHasNonnegativeFourier spikeUniformFour.prob := by
  intro χ
  have hterm (v : Fin 2 → ZMod 2) :
      (spikeUniformFour.prob v : ℂ)*conj (χ v) =
      (if v = 0 then (1/4 : ℂ) else 0) + (3/16 : ℂ)*conj (χ v) := by
    by_cases hv : v = 0
    · subst v
      norm_num [spikeUniformFour]
    · simp [spikeUniformFour, hv]
  have hcoef : pqcMassFourierCoefficient spikeUniformFour.prob χ =
      (1/4 : ℂ)+(3/16 : ℂ)*conj (∑ v, χ v) := by
    unfold pqcMassFourierCoefficient
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
    simp
  rw [hcoef, AddChar.sum_eq_ite]
  by_cases hχ : χ = 0 <;> simp [hχ]
  norm_num

/-- The probability concerns all output labels at once and every input matrix. -/
private theorem nonflat_all_label_failure_probability :
    finiteHashAverage (fun M : Matrix (Fin 2) Unit (ZMod 2) =>
      if ∃ y : Unit → ZMod 2,
        (7/8 : ℝ) < |2*pqcLinearSyndromeMass M spikeUniformFour y-1|
      then 1 else 0) ≤ (1/2 : ℝ) := by
  have h := pqc_positive_linear_hash_flatness_probability (ZMod 2) (Fin 2) Unit
    spikeUniformFour spike_positive (7/8) (by norm_num)
  norm_num [Fintype.card_fun, spikeUniformFour] at h
  exact h

/-- Original complete source consumer or boundary fixture for `nonflat_exact_excess_mean`; original hypotheses are retained. -/
private theorem nonflat_exact_excess_mean :
    finiteHashAverage (fun M : Matrix (Fin 2) Unit (ZMod 2) =>
      2*pqcLinearSyndromeMass M spikeUniformFour 0-1) = (7/16 : ℝ) := by
  have h := pqc_linear_zero_excess_average (ZMod 2) (Fin 2) Unit spikeUniformFour
  norm_num [Fintype.card_fun, spikeUniformFour] at h
  exact h

/-- The rank-deficient zero matrix is an actual bad member of the family. -/
private theorem zero_matrix_excess :
    2*pqcLinearSyndromeMass (0 : Matrix (Fin 2) Unit (ZMod 2)) spikeUniformFour 0-1 = 1 := by
  have hhash (v : Fin 2 → ZMod 2) :
      finiteLinearMatrixHash (0 : Matrix (Fin 2) Unit (ZMod 2)) v = 0 := by
    funext j
    simp [finiteLinearMatrixHash]
  have hmass : pqcLinearSyndromeMass (0 : Matrix (Fin 2) Unit (ZMod 2)) spikeUniformFour 0 = 1 := by
    simpa only [pqcLinearSyndromeMass, hhash, ite_true] using spikeUniformFour.sum_one
  rw [hmass]
  norm_num

/-- Empty output coordinates retain the literal zero event budget. -/
private theorem empty_output_no_bad_syndrome (ε : ℝ) (hε : 0 < ε) :
    finiteHashAverage (fun M : Matrix (Fin 2) Empty (ZMod 2) =>
      if ∃ y : Empty → ZMod 2,
        ε < |(Fintype.card (Empty → ZMod 2) : ℝ)*pqcLinearSyndromeMass M spikeUniformFour y-1|
      then 1 else 0) ≤ 0 := by
  have h := pqc_positive_linear_hash_flatness_probability (ZMod 2) (Fin 2) Empty
    spikeUniformFour spike_positive ε hε
  simpa using h

private noncomputable def emptyInput : FinDist (Empty → ZMod 2) where
  prob _ := 1
  nonneg _ := by norm_num
  sum_one := by simp

/-- Empty input cannot become surjective to two outputs by a rank assumption. -/
private theorem empty_input_exact_excess :
    finiteHashAverage (fun M : Matrix Empty Unit (ZMod 2) =>
      2*pqcLinearSyndromeMass M emptyInput 0-1) = 1 := by
  have h := pqc_linear_zero_excess_average (ZMod 2) Empty Unit emptyInput
  norm_num [Fintype.card_fun, emptyInput] at h
  exact h

private noncomputable def pointAtOne : FinDist (Unit → ZMod 2) where
  prob v := if v = 1 then 1 else 0
  nonneg _ := by split <;> norm_num
  sum_one := by simp

/-- A normalized, nonnegative input need not have a positive spectrum. -/
private theorem positive_spectrum_cannot_be_omitted :
    ¬pqcMassHasNonnegativeFourier pointAtOne.prob := by
  intro hpos
  let M : Matrix Unit Unit (ZMod 2) := fun _ _ => 1
  have hz : pqcLinearSyndromeMass M pointAtOne 0 = 0 := by
    unfold pqcLinearSyndromeMass
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v = 1
    · subst v
      have hn : finiteLinearMatrixHash M (1 : Unit → ZMod 2) ≠ 0 := by
        intro h
        have hx := congrFun h ()
        norm_num [M, finiteLinearMatrixHash] at hx
      simp [hn]
    · simp [pointAtOne, hv]
  have h := pqc_linear_zero_excess_nonneg M pointAtOne hpos
  rw [hz] at h
  norm_num at h

end QatlibTests.PQCPositiveFourierHashRegression
