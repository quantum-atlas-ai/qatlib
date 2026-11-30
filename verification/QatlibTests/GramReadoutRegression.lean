/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CopyEvolution.GramReadout.ColumnPreparation
import Qatlib.Concepts.CopyEvolution.GramReadout.ColumnPhaseReadout

/-!
# Gram preparation and phase readout regressions

Complex data distinguish the Gram matrix from its transpose. A second data set
has two unequal positive eigenvalues and distinct exact phase labels.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GramReadout

open Matrix
open Qatlib.Concepts.CopyEvolution.GramReadout
open Qatlib.Concepts.CopyEvolution.GramReadout
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Two linearly independent columns with a nonreal overlap. -/
private def complexData : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 1, 1]

/-- The first data entry excludes the zero-matrix case. -/
private theorem complex_data_ne_zero : complexData ≠ 0 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  norm_num [complexData] at he

/-- The complex data have joint Euclidean norm two. -/
private theorem complex_data_norm : columnNorm complexData = 2 := by
  have hs : columnNorm complexData ^ 2 = 4 := by
    rw [columnNorm, norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type]
    norm_num [conjugateColumnAmplitudes, complexData, Fin.sum_univ_two]
  have hn := column_norm_pos complexData complex_data_ne_zero
  nlinarith

example : PartialTrace (outerProduct (normalizedColumnState complexData)) =
    columnGramDensity complexData ∧
    (columnGramDensity complexData 0 1).im = 1 / 4 ∧
    (columnGramDensity complexData 1 0).im = -(1 / 4) := by
  refine ⟨partial_trace_column_state _, ?_, ?_⟩ <;>
    rw [columnGramDensity, complex_data_norm] <;>
    norm_num [complexData, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_im, Complex.mul_re, pow_two, Complex.inv_re,
      Complex.inv_im, Complex.normSq_apply]

example : ∃ U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
    ApplyGate U (Ket (0, 1)) = normalizedColumnState complexData ∧
    PartialTrace (outerProduct (ApplyGate U (Ket (0, 1)))) = columnGramDensity complexData :=
  exists_column_preparation_unitary complexData complex_data_ne_zero (0, 1)

example : ‖toEuclidean_fromVec (normalizedColumnState complexData)‖ = 1 ∧
    (columnGramDensity complexData).traceNorm = 1 ∧ ‖columnGramDensity complexData‖ ≤ 1 :=
  ⟨normalized_column_state complexData complex_data_ne_zero,
    column_gram_norms complexData complex_data_ne_zero⟩

/-- Unit component states with a nonreal relative phase. -/
private def components : Fin 2 → QState (Fin 2) := ![![1, 0], ![Complex.I, 0]]

/-- Unequal positive weights with squared sum one. -/
private noncomputable def weights : Fin 2 → ℝ := ![3/5, 4/5]

example : normalizedColumnState (gramColumn components weights) = gramState components weights ∧
    columnGramDensity (gramColumn components weights) = gramMatrix components weights := by
  have hψ (i : Fin 2) : Normalized (components i) := by
    fin_cases i <;> norm_num [Normalized, Fin.sum_univ_two, components]
  have hw (i : Fin 2) : 0 ≤ weights i := by
    fin_cases i <;> norm_num [weights]
  have hs : ∑ i, weights i ^ 2 = 1 := by norm_num [Fin.sum_univ_two, weights]
  exact ⟨normalized_columns_eq_weighted_state hψ hw hs, column_gram_eq_weighted_gram hψ hw hs⟩

/-- Orthogonal columns with squared Euclidean norms one and three. -/
private def gridData : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 1; 0, 1]

/-- The second test matrix has a nonzero first column. -/
private theorem grid_data_ne_zero : gridData ≠ 0 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 2) ℂ => A 0 0) h
  norm_num [gridData] at he

/-- The two spectral weights of the grid data. -/
private noncomputable def gridEigenvalues : Fin 2 → ℝ := ![1/4, 3/4]

/-- Distinct labels of the phases for the two eigenvalues on the eight-point clock. -/
private def gridLabels : Fin 2 → Fin 8 := ![7, 5]

/-- The conventional Gram density of the grid data is diagonal with two positive weights. -/
private theorem grid_gram_diagonal :
    columnGramDensity gridData = diagonal (fun i => (gridEigenvalues i : ℂ)) := by
  have hs : columnNorm gridData ^ 2 = 4 := by
    rw [columnNorm, norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type]
    norm_num [conjugateColumnAmplitudes, gridData, Fin.sum_univ_succ]
  have hn : columnNorm gridData = 2 := by
    have hp := column_norm_pos gridData grid_data_ne_zero
    nlinarith
  rw [columnGramDensity, hn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gridData, gridEigenvalues, Matrix.mul_apply,
      Fin.sum_univ_succ, pow_two, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example (n : ℕ) (hn : 0 < n) :
    let X := copyQPEOutput 2 8 n (columnGramDensity gridData)
    X.PosSemidef ∧ X.trace = 1 ∧
      (X - ∑ i, (gridEigenvalues i : ℂ) • outerProduct
        (fun p : Fin 8 × (Bool × Fin 2) =>
          if p.2.1 then 0 else if p.1 = gridLabels i then (1 : Operator 2) p.2.2 i else 0)
      ).traceNorm ≤ 8 * (8 - 1 : ℕ) * Real.pi ^ 2 / (n : ℝ) := by
  refine column_gram_copy_qpe_on_grid gridData grid_data_ne_zero (by decide) hn
    1 gridEigenvalues gridLabels (Submonoid.one_mem _) (by simpa using grid_gram_diagonal) ?_
  intro i
  have hphase : -gridEigenvalues i / 2 - ((gridLabels i).val : ℝ) / ((8 : ℕ) : ℝ) = -1 := by
    fin_cases i <;> norm_num [gridEigenvalues, gridLabels]
  have hfloor : ⌊(-1 : ℝ) + 1/2⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num)
  rw [phaseDistance, hphase, hfloor]
  norm_num

example :
    ∃ eig : Fin 2 → ℝ, (∀ i, 0 ≤ eig i) ∧ (∑ i, eig i = 1) ∧
      |copyQPELabelMass 2 8 (copyQPEOutput 2 8 1024 (columnGramDensity gridData)) 7 -
        ∑ i, eig i * ‖qpeKernel 8 (-eig i / 2) 7‖ ^ 2| ≤
        8 * (8 - 1 : ℕ) * Real.pi ^ 2 / (1024 : ℝ) := by
  obtain ⟨_, eig, _, _, hpos, hsum, h⟩ :=
    column_gram_copy_qpe_spectral (M := 8) (n := 1024) gridData grid_data_ne_zero
      (by decide) (by decide)
  exact ⟨eig, hpos, hsum, by simpa using h {7}⟩

#print axioms column_norm_pos
#print axioms normalized_column_state
#print axioms trace_gram_eq_column_norm_sq
#print axioms partial_trace_column_state
#print axioms column_gram_is_density
#print axioms weighted_gram_state_norm
#print axioms normalized_columns_eq_weighted_state
#print axioms column_gram_eq_weighted_gram
#print axioms exists_column_preparation_unitary
#print axioms column_gram_norms
#print axioms column_gram_copy_qpe_spectral
#print axioms column_gram_copy_qpe_on_grid

end QatlibTests.GramReadout
