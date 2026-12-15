/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Walks.WalkSearch.RankOneSpectralSearch
public import Qatlib.Papers.QWalkDiff01.MainResults.TimeAverage
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Column compression of the four-cycle

The depth-one glued trees in arXiv:quant-ph/0103020v1 give a four-cycle.
The vertex order is left root, the two identified leaves, right root.
Column coordinates store the amplitude at each vertex in that column.
-/

namespace Qatlib.Papers.QWalkDiff01

noncomputable section

open Matrix Complex Filter
open scoped Topology Interval
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QWalkDiff01.MainResults
open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch

/-- The graph Laplacian at depth one and jump rate one. -/
def fourCycleLaplacian : Matrix (Fin 4) (Fin 4) ℂ :=
  !![2, -1, -1, 0; -1, 2, 0, -1; -1, 0, 2, -1; 0, -1, -1, 2]

/-- Lift the three column amplitudes by repeating the middle coordinate. -/
def liftColumns (a : Fin 3 → ℂ) : Fin 4 → ℂ := ![a 0, a 1, a 1, a 2]

/-- The induced Jacobi operator in per-vertex column coordinates. -/
def columnLaplacian : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, -2, 0; -1, 2, -1; 0, -2, 2]

/-- At energy 2 the antisymmetric root and leaf vectors are independent.
The leaf mode is orthogonal to every column-uniform vector. -/
theorem four_cycle_double_energy :
    let u : Fin 4 → ℂ := ![1, 0, 0, -1]
    let v : Fin 4 → ℂ := ![0, 1, -1, 0]
    fourCycleLaplacian *ᵥ u = (2 : ℂ) • u ∧
    fourCycleLaplacian *ᵥ v = (2 : ℂ) • v ∧
    LinearIndependent ℂ (![u, v] : Fin 2 → Fin 4 → ℂ) ∧
    ∀ a, star v ⬝ᵥ liftColumns a = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      norm_num [fourCycleLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;>
      norm_num [fourCycleLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [Fintype.linearIndependent_iff]
    intro g h i
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i
    · simpa [Fin.sum_univ_two] using h0
    · simpa [Fin.sum_univ_two] using h1
  · intro a
    simp [liftColumns, dotProduct, Fin.sum_univ_succ]

private def mode (r : Fin 3) : Fin 3 → ℂ :=
  ![![1, 1, 1], ![1, 0, -1], ![1, -1, 1] ] r

private def energy (r : Fin 3) : ℝ := ![0, 2, 4] r

private def coefficients (a : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(a 0 + 2 * a 1 + a 2) / 4, (a 0 - a 2) / 2, (a 0 - 2 * a 1 + a 2) / 4]

private theorem column_mode (r : Fin 3) :
    columnLaplacian *ᵥ mode r = (energy r : ℂ) • mode r := by
  ext i
  fin_cases r <;> fin_cases i <;>
    norm_num [columnLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mode, energy]

private theorem lifted_mode (r : Fin 3) :
    fourCycleLaplacian *ᵥ liftColumns (mode r) = (energy r : ℂ) • liftColumns (mode r) := by
  ext i
  fin_cases r <;> fin_cases i <;>
    norm_num [fourCycleLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      liftColumns, mode, energy]

private theorem column_decomposition (a : Fin 3 → ℂ) :
    (∑ r, coefficients a r • mode r) = a := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_succ, coefficients, mode] <;> ring

private theorem lift_sum (f : Fin 3 → Fin 3 → ℂ) :
    liftColumns (∑ r, f r) = ∑ r, liftColumns (f r) := by
  ext i
  fin_cases i <;> simp [liftColumns, Finset.sum_apply]

private theorem lift_smul (c : ℂ) (a : Fin 3 → ℂ) :
    liftColumns (c • a) = c • liftColumns a := by
  ext i
  fin_cases i <;> simp [liftColumns]

/-- Every column-uniform input evolves in the three-dimensional column space.
The compression intertwines the actual matrix exponentials for all real times. -/
theorem four_cycle_column_evolution (t : ℝ) (a : Fin 3 → ℂ) :
    HamiltonianEvolution fourCycleLaplacian t *ᵥ liftColumns a =
      liftColumns (HamiltonianEvolution columnLaplacian t *ᵥ a) := by
  rw [← column_decomposition a, lift_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, lift_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [lift_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hamiltonianEvolution_eigenvector _ _ _ _ (lifted_mode r),
    hamiltonianEvolution_eigenvector _ _ _ _ (column_mode r), lift_smul, lift_smul]

private def rootCoefficients : Fin 3 → ℝ := ![1 / 4, -1 / 2, 1 / 4]

private theorem right_root_amplitude (t : ℝ) :
    (HamiltonianEvolution fourCycleLaplacian t *ᵥ liftColumns ![1, 0, 0]) 3 =
      spectralAmplitude rootCoefficients energy t := by
  rw [four_cycle_column_evolution]
  change (HamiltonianEvolution columnLaplacian t *ᵥ ![1, 0, 0]) 2 = _
  rw [← column_decomposition (![1, 0, 0] : Fin 3 → ℂ), Matrix.mulVec_sum]
  simp only [Finset.sum_apply, spectralAmplitude]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.mulVec_smul, hamiltonianEvolution_eigenvector _ _ _ _ (column_mode r)]
  fin_cases r <;>
    norm_num [coefficients, mode, energy, rootCoefficients] <;>
    congr 1 <;> ring

/-- The actual right-root Born probability from the left root has Cesàro
limit 3/8. The three column eigenvalues are distinct. -/
theorem four_cycle_cesaro_limit :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T,
      ‖(HamiltonianEvolution fourCycleLaplacian t *ᵥ
        liftColumns ![1, 0, 0]) 3‖ ^ 2) atTop (𝓝 (3 / 8 : ℝ)) := by
  have hE (r s : Fin 3) (h : energy r = energy s) : r = s := by
    fin_cases r <;> fin_cases s <;> norm_num [energy] at *
  have hsum : (∑ r, rootCoefficients r ^ 2) = (3 / 8 : ℝ) := by
    norm_num [rootCoefficients, Fin.sum_univ_succ]
  have h := tendsto_timeAverage_eigenTransitionProb rootCoefficients energy hE
  rw [hsum] at h
  simpa only [right_root_amplitude, normSq_spectralAmplitude] using h

end

end Qatlib.Papers.QWalkDiff01
