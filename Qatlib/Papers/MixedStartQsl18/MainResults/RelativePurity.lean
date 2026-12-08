/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QuantumInfo.Channels.Bundled
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Relative-purity domain for a mixed initial state

On the excited/ground basis of the amplitude-damping model in
[Wu and Yu][WuYu2018MixedStartQsl], the signed scalar trace difference stays real even when the cosine equation
in Eq. (1) has no real solution. The Kraus channel below has amplitude 3/5.
-/

namespace Qatlib.Papers.MixedStartQsl18.MainResults

open scoped ComplexOrder
open Matrix

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Kraus matrices in excited/ground order at the source amplitude 3/5. -/
def dampingKraus : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![3 / 5, 0; 0, 1], !![0, 0; 4 / 5, 0]]

/-- The adjoint Kraus products sum to the identity. -/
theorem damping_kraus_complete :
    (∑ k, (dampingKraus k).conjTranspose * dampingKraus k) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [dampingKraus, Fin.sum_univ_two, map_ofNat]

/-- The complex trace-preserving, completely positive amplitude-damping map. -/
def dampingChannel : CPTPMap (Fin 2) (Fin 2) ℂ :=
  CPTPMap.of_kraus_CPTPMap dampingKraus damping_kraus_complete

/-- The mixed initial state at the source Bloch coordinates (0, 0, −1/2). -/
def initialState : MState (Fin 2) where
  M := HermitianMat.diagonal ℂ ![1 / 4, 3 / 4]
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.diagonal_mat, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  tr := by
    norm_num [HermitianMat.trace_diagonal, Fin.sum_univ_two]

/-- The actual density state obtained by applying the bundled channel. -/
def finalState : MState (Fin 2) := dampingChannel initialState

/-- The initial density matrix in the source basis. -/
theorem initial_matrix :
    initialState.m = Matrix.diagonal (![1 / 4, 3 / 4] : Fin 2 → ℂ) := by
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [initialState, MState.m]

/-- Channel application gives the excited and ground populations 9/100 and 91/100. -/
theorem final_matrix :
    finalState.m = Matrix.diagonal (![9 / 100, 91 / 100] : Fin 2 → ℂ) := by
  change MatrixMap.of_kraus dampingKraus dampingKraus initialState.m = _
  rw [initial_matrix, MatrixMap.of_kraus, LinearMap.sum_apply]
  change (∑ k, dampingKraus k * Matrix.diagonal (![1 / 4, 3 / 4] : Fin 2 → ℂ) *
    (dampingKraus k).conjTranspose) = _
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> norm_num [dampingKraus, Fin.sum_univ_two, map_ofNat]

/-- The two actual density matrices are both strictly positive. -/
theorem both_positive : initialState.m.PosDef ∧ finalState.m.PosDef := by
  rw [initial_matrix, final_matrix]
  constructor <;> rw [Matrix.posDef_diagonal_iff] <;>
    intro i <;> fin_cases i <;> norm_num [Complex.lt_def]

/-- The two actual density matrices each have complex trace one. -/
theorem both_trace_one : initialState.m.trace = 1 ∧ finalState.m.trace = 1 :=
  ⟨initialState.tr', finalState.tr'⟩

/-- The source reference purity, computed by the actual complex trace. -/
theorem initial_purity : (initialState.m * initialState.m).trace = 5 / 8 := by
  rw [initial_matrix, Matrix.diagonal_mul_diagonal]
  norm_num [Matrix.trace_diagonal, Fin.sum_univ_two, Pi.mul_apply]

/-- The source cross overlap, computed by the actual complex trace. -/
theorem cross_overlap : (initialState.m * finalState.m).trace = 141 / 200 := by
  rw [initial_matrix, final_matrix, Matrix.diagonal_mul_diagonal]
  norm_num [Matrix.trace_diagonal, Fin.sum_univ_two, Pi.mul_apply]

/-- The radicand in Eq. (1), expressed using the real parts of the two traces. -/
def relativePurity : ℝ :=
  (initialState.m * finalState.m).trace.re / (initialState.m * initialState.m).trace.re

/-- The Eq. (1) radicand of the physical input and output is 141/125, above one. -/
theorem relative_purity_gt_one : relativePurity = 141 / 125 ∧ 1 < relativePurity := by
  have h : relativePurity = 141 / 125 := by
    rw [relativePurity, initial_purity, cross_overlap]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- No real angle has cosine equal to the square root of this radicand. -/
theorem no_real_relative_purity_angle :
    ¬ ∃ θ : ℝ, Real.cos θ = Real.sqrt relativePurity := by
  rintro ⟨θ, h⟩
  have hs : 1 < Real.sqrt relativePurity := by
    apply Real.lt_sqrt_of_sq_lt
    simpa using relative_purity_gt_one.2
  rw [← h] at hs
  exact (not_lt_of_ge (Real.cos_le_one θ)) hs

/-- The signed scalar overlap difference remains real and equals −2/25. -/
theorem real_scalar_difference :
    (initialState.m * initialState.m).trace.re -
      (initialState.m * finalState.m).trace.re = -(2 / 25 : ℝ) := by
  rw [initial_purity, cross_overlap]
  norm_num

/-- At zero coherence and Bloch coordinate −1/2 the printed squared-radius formula
    differs from the actual reference purity. -/
theorem printed_bloch_purity_ne :
    (initialState.m * initialState.m).trace.re ≠ (0 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2 := by
  rw [initial_purity]
  norm_num

end
end Qatlib.Papers.MixedStartQsl18.MainResults
