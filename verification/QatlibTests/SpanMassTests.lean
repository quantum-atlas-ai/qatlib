/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SpanProgReich09.MainResults.SpectralMass
public import QatlibTests.SpanGapTests

@[expose] public section


/-!
# Corrected inverse-eigenvalue mass regression

Actual matrices and nonzero kernel witnesses test a nonzero spectral sum, zero
eigenvalue exclusion, and complex conjugation in the constructed inverse vector.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Foundations.PureStateMath.KernelGap
open Qatlib.Papers.SpanProgReich09.MainResults
open QatlibTests.SpanGapTests

namespace QatlibTests.SpanMassTests

/-- The actual unit low mode contributes inverse spectral mass one. -/
theorem unitMass : invMass witnessTwo (1 : Matrix (Fin 2) (Fin 2) ℂ) eigenTwo 1 = 1 := by
  norm_num [invMass, colOverlap, witnessTwo, eigenTwo,
    Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- The source theorem has a nonzero concrete kernel witness and actual eigenframe. -/
theorem sourceUnit :
    (∀ i, eigenTwo i ≤ 1 ∧
      colOverlap witnessTwo (1 : Matrix (Fin 2) (Fin 2) ℂ) i ≠ 0 → 0 < eigenTwo i) ∧
      (1 : ℝ) * invMass witnessTwo (1 : Matrix (Fin 2) (Fin 2) ℂ) eigenTwo 1 ≤ 4 := by
  have hover : (1 : ℝ) * sqNorm witnessTwo ≤
      ‖Qatlib.Foundations.PureStateMath.Inner witnessTwo witnessTwo‖ ^ 2 := by
    norm_num [sqNorm, witnessTwo, Qatlib.Foundations.PureStateMath.Inner,
      dotProduct, Fin.sum_univ_two]
  have hn : ∀ i, 0 ≤ eigenTwo i := by intro i; fin_cases i <;> norm_num [eigenTwo]
  simpa only [one_mul, mul_one, invMass, colOverlap] using theorem89 diagTwo diagTwoPsd witnessTwo witnessTwo 1
    (by norm_num) witnessNonzero witnessKernel hover (1 : Matrix (Fin 2) (Fin 2) ℂ)
    eigenTwo (by simp) lowEigenframe hn 1 (by norm_num)

/-- The perturbed operator has one unit mode and one zero mode. -/
def eigenZero : Fin 2 → ℝ := ![1, 0]

/-- The exact eigen-equation retains the zero mode of the actual rank-one projector. -/
theorem zeroEigenframe :
    ((0 : Matrix (Fin 2) (Fin 2) ℂ) +
      Matrix.vecMulVec witnessTwo (fun i => star (witnessTwo i))) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i => (eigenZero i : ℂ)) := by
  simp only [zero_add, Matrix.mul_one, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessTwo, eigenZero, Matrix.vecMulVec_apply, Matrix.diagonal_apply]

/-- The actual zero eigenvalue has zero target overlap and cannot be an included denominator. -/
theorem zeroModeAbsent :
    eigenZero 1 = 0 ∧
      colOverlap witnessTwo (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 0 := by
  norm_num [eigenZero, colOverlap, witnessTwo,
    Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- A cutoff at zero has no included modes rather than relying on a nonzero numerator over zero. -/
theorem zeroMass : invMass witnessTwo (1 : Matrix (Fin 2) (Fin 2) ℂ) eigenZero 0 = 0 := by
  norm_num [invMass, eigenZero, colOverlap, witnessTwo,
    Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- A genuinely complex target used to check the inverse vector's conjugation. -/
def phaseTarget : Fin 2 → ℂ := ![Complex.I, 0]

/-- The non-real target has the same unit inverse mass. -/
theorem phaseMass :
    invMass phaseTarget (1 : Matrix (Fin 2) (Fin 2) ℂ) eigenZero 1 = 1 := by
  norm_num [invMass, eigenZero, colOverlap, phaseTarget,
    Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- The actual conjugated inverse coefficients reconstruct the positive-phase target. -/
theorem phaseCoeffs :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      (fun i => if eigenZero i ≤ 1 ∧
        colOverlap phaseTarget (1 : Matrix (Fin 2) (Fin 2) ℂ) i ≠ 0 then
        star (colOverlap phaseTarget (1 : Matrix (Fin 2) (Fin 2) ℂ) i) /
          (eigenZero i : ℂ) else 0) = phaseTarget := by
  simp only [Matrix.one_mulVec]
  ext i
  fin_cases i <;> norm_num [eigenZero, colOverlap, phaseTarget,
    Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- The complex target's rank-one operator satisfies the same actual spectral equation. -/
theorem phaseEigenframe :
    ((0 : Matrix (Fin 2) (Fin 2) ℂ) +
      Matrix.vecMulVec phaseTarget (fun i => star (phaseTarget i))) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i => (eigenZero i : ℂ)) := by
  simp only [zero_add, Matrix.mul_one, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseTarget, eigenZero, Matrix.vecMulVec_apply, Matrix.diagonal_apply]

/-- The corrected source theorem also has satisfiable non-real target data and a zero mode. -/
theorem sourcePhase :
    (∀ i, eigenZero i ≤ 1 ∧
      colOverlap phaseTarget (1 : Matrix (Fin 2) (Fin 2) ℂ) i ≠ 0 → 0 < eigenZero i) ∧
      (1 : ℝ) * invMass phaseTarget (1 : Matrix (Fin 2) (Fin 2) ℂ) eigenZero 1 ≤ 4 := by
  have hover : (1 : ℝ) * sqNorm witnessTwo ≤
      ‖Qatlib.Foundations.PureStateMath.Inner phaseTarget witnessTwo‖ ^ 2 := by
    norm_num [sqNorm, witnessTwo, phaseTarget, Qatlib.Foundations.PureStateMath.Inner,
      dotProduct, Fin.sum_univ_two]
  have hn : ∀ i, 0 ≤ eigenZero i := by intro i; fin_cases i <;> norm_num [eigenZero]
  simpa only [one_mul, mul_one, invMass, colOverlap] using theorem89 (0 : Matrix (Fin 2) (Fin 2) ℂ)
    Matrix.PosSemidef.zero phaseTarget witnessTwo 1 (by norm_num) witnessNonzero (by simp)
    hover (1 : Matrix (Fin 2) (Fin 2) ℂ) eigenZero (by simp) phaseEigenframe hn 1 (by norm_num)

end QatlibTests.SpanMassTests
