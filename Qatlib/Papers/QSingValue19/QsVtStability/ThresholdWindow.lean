/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.Pseudoinverse

@[expose] public section

/-!
# A singular value in the excluded threshold window

Corollary 42 of [GilyenSuLowWiebe2019], arXiv:1806.01838v1, p. 39, Eq. (50),
excludes the threshold window on both sides of the implemented operator. Its
comparison operator retains the singular value at the threshold. On this two-dimensional
example the resulting operator-norm error equals one half for every implementation.

The example concerns the displayed operator inequality. The subsequent application
to an input vector assumes that it has no overlap with the window. That promise
excludes the vector on which the discrepancy occurs here.

## References

* [Gilyén et al., 2019][GilyenSuLowWiebe2019], Definition 24 and Corollary 42.
-/

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.QSingValue19.ThresholdExample

/-- A reflection whose upper left entry is the threshold. -/
def signalUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  !![3 / 5, 4 / 5; 4 / 5, -(3 / 5)]

/-- Use the first coordinate as both the input and output signal space. -/
def signalProjector : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]

/-- The singular values, in decreasing order, of the compressed signal. -/
def values : Fin 2 → ℝ := ![3 / 5, 0]

/-- Definition 24 with both singular bases equal to the identity. -/
def selectValues (S : Set ℝ) : Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  exact signalProjector * diagonal (fun i => if values i ∈ S then (1 : ℂ) else 0) *
    signalProjector

/-- The compression by the two equal orthogonal projectors is already diagonal
with nonnegative ordered entries. Thus the identity matrices give its singular bases. -/
theorem projected_signal :
    signalUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    IsOrthogonalProjector signalProjector ∧
    signalProjector * signalUnitary * signalProjector =
      diagonal (fun i => (values i : ℂ)) ∧
    0 ≤ values 1 ∧ values 1 ≤ values 0 := by
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [signalUnitary, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat]
  · change signalProjector * signalProjector = signalProjector
    rw [signalProjector, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num
  · change signalProjectorᴴ = signalProjector
    simp [signalProjector]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [signalProjector, signalUnitary, values, diagonal_mul, mul_diagonal, diagonal_apply]
  · norm_num [values]
  · norm_num [values]

private theorem select_threshold {S : Set ℝ} (h : (3 / 5 : ℝ) ∈ S) :
    selectValues S = signalProjector := by
  classical
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selectValues, signalProjector, values, mul_diagonal, h]

private theorem projector_norm : ‖signalProjector‖ = 1 := by
  have h := projected_signal.2.1
  have he := Matrix.l2_opNorm_conjTranspose_mul_self signalProjector
  rw [show signalProjectorᴴ = signalProjector from h.2,
    show signalProjector * signalProjector = signalProjector from h.1] at he
  have hp : 0 < ‖signalProjector‖ := norm_pos_iff.mpr (by
    intro hzero
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hzero
    norm_num [signalProjector] at this)
  nlinarith

private theorem inverse_signal :
    matrixPseudoinverse (signalProjector * signalUnitary * signalProjector) =
      (5 / 3 : ℝ) • signalProjector := by
  have hp : signalProjector * signalProjector = signalProjector := projected_signal.2.1.1
  have hA : signalProjector * signalUnitary * signalProjector =
      (3 / 5 : ℝ) • signalProjector := by
    rw [projected_signal.2.2.1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [signalProjector, values, diagonal_apply, Complex.real_smul]
  rw [hA]
  symm
  apply matrixPseudoinverse_unique
  · norm_num [smul_mul_assoc, mul_smul_comm, ← mul_smul, hp]
  · norm_num [smul_mul_assoc, mul_smul_comm, ← mul_smul, hp]
  · norm_num [smul_mul_assoc, mul_smul_comm, ← mul_smul, hp]
    exact projected_signal.2.1.2
  · norm_num [smul_mul_assoc, mul_smul_comm, ← mul_smul, hp]
    exact projected_signal.2.1.2

/-- Eq. (50) at threshold 3/5 and window radius 1/10 has error exactly 1/2,
so in particular it fails for tolerance 1/10. The middle matrix can be arbitrary,
including any block obtained by preparing and projecting the phase ancilla. -/
theorem corollary42_window_error (M : Matrix (Fin 2) (Fin 2) ℂ) :
    let t : ℝ := 3 / 5
    let W := selectValues (Set.Icc (t - 1 / 10) (t + 1 / 10))
    let T := selectValues (Set.Ici t)
    let A := signalProjector * signalUnitary * signalProjector
    ‖(signalProjector - W) * M * (signalProjector - W) -
      T * ((t / 2) • matrixPseudoinverse A) * T‖ = 1 / 2 := by
  dsimp only
  have hp : signalProjector * signalProjector = signalProjector := projected_signal.2.1.1
  rw [select_threshold (S := Set.Icc _ _) (by norm_num [Set.mem_Icc]),
    select_threshold (S := Set.Ici _) (by norm_num [Set.mem_Ici]), inverse_signal,
    sub_self, zero_mul, zero_mul, zero_sub, norm_neg, ← mul_smul,
    mul_smul_comm, hp, smul_mul_assoc, hp, norm_smul, projector_norm]
  norm_num

end Qatlib.Papers.QSingValue19.ThresholdExample
