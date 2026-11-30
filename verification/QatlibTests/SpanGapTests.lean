/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SpanProgReich09.MainResults.RankOneGap

@[expose] public section


/-!
# Rank-one kernel-gap regression tests

The positive cases use actual nonzero witnesses and Hermitian matrices. The
negative cases retain every legacy hypothesis while demonstrating failure of
its missing-witness conclusion. Complex phases check the conjugated rank-one
operator rather than a real-only surrogate.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Papers.SpanProgReich09.MainResults
open Qatlib.Foundations.PureStateMath.KernelGap

namespace QatlibTests.SpanGapTests

/-- A positive semidefinite matrix with a nontrivial kernel and positive complement. -/
def diagTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 2]

/-- The source target vector includes a non-real amplitude. -/
def targetTwo : Fin 2 → ℂ := ![1, Complex.I]

/-- The actual nonzero kernel vector for the diagonal matrix. -/
def witnessTwo : Fin 2 → ℂ := ![1, 0]

/-- The concrete diagonal matrix is positive semidefinite. -/
theorem diagTwoPsd : diagTwo.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

/-- The concrete kernel vector is nonzero. -/
theorem witnessNonzero : witnessTwo ≠ 0 := by
  intro h
  have hi := congrFun h 0
  norm_num [witnessTwo] at hi

/-- The declared witness lies in the actual matrix kernel. -/
theorem witnessKernel : diagTwo *ᵥ witnessTwo = 0 := by
  ext i
  fin_cases i <;> norm_num [diagTwo, witnessTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The complex target and nonzero kernel witness satisfy the unit overlap budget. -/
theorem witnessOverlap :
    (1 : ℝ) * sqNorm witnessTwo ≤
      ‖Qatlib.Foundations.PureStateMath.Inner targetTwo witnessTwo‖ ^ 2 := by
  norm_num [sqNorm, witnessTwo, targetTwo, Qatlib.Foundations.PureStateMath.Inner,
    dotProduct, Fin.sum_univ_two]

/-- The corrected theorem applies to the concrete model for every input vector. -/
theorem complexGap (ξ : Fin 2 → ℂ) :
    ‖Qatlib.Foundations.PureStateMath.Inner targetTwo ξ‖ ^ 2 ≤
      sqNorm ((diagTwo + Matrix.vecMulVec targetTwo (fun i => star (targetTwo i))) *ᵥ ξ) := by
  have h := psdGapBound diagTwo diagTwoPsd targetTwo witnessTwo 1
    witnessNonzero witnessKernel witnessOverlap ξ
  simpa only [one_mul] using h

/-- The non-real rank-one matrix has the conjugated bra and acts on a basis vector correctly. -/
theorem complexRankOne :
    Matrix.vecMulVec targetTwo (fun i => star (targetTwo i)) *ᵥ (![1, 0] : Fin 2 → ℂ) =
      targetTwo := by
  rw [rankOneAct]
  norm_num [targetTwo, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_two]

/-- The one-dimensional corrected gap is attained at equality by a nonzero witness. -/
theorem boundaryEqual :
    ‖Qatlib.Foundations.PureStateMath.Inner (fun _ : Fin 1 => (1 : ℂ))
      (fun _ : Fin 1 => (1 : ℂ))‖ ^ 2 =
      sqNorm (((0 : Matrix (Fin 1) (Fin 1) ℂ) +
        Matrix.vecMulVec (fun _ => 1) (fun _ => 1)) *ᵥ (fun _ => 1)) := by
  norm_num [sqNorm, Qatlib.Foundations.PureStateMath.Inner,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]

/-- A nonzero unit witness cannot satisfy the larger overlap budget used by the bad zero case. -/
theorem largeRejected :
    ¬(2 * sqNorm (fun _ : Fin 1 => (1 : ℂ)) ≤
      ‖Qatlib.Foundations.PureStateMath.Inner (fun _ : Fin 1 => (1 : ℂ))
        (fun _ : Fin 1 => (1 : ℂ))‖ ^ 2) := by
  norm_num [sqNorm, Qatlib.Foundations.PureStateMath.Inner, dotProduct]

/-- All original kernel-gap hypotheses hold for the zero witness although the endpoint fails. -/
theorem zeroCounter :
    (0 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef ∧
      (0 : ℝ) < 2 ∧
      (0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ (0 : Fin 1 → ℂ) = 0 ∧
      2 * sqNorm (0 : Fin 1 → ℂ) ≤
        ‖Qatlib.Foundations.PureStateMath.Inner (fun _ : Fin 1 => (1 : ℂ)) 0‖ ^ 2 ∧
      ¬(2 * ‖Qatlib.Foundations.PureStateMath.Inner (fun _ : Fin 1 => (1 : ℂ))
        (fun _ : Fin 1 => (1 : ℂ))‖ ^ 2 ≤
        sqNorm (((0 : Matrix (Fin 1) (Fin 1) ℂ) +
          Matrix.vecMulVec (fun _ => 1) (fun _ => 1)) *ᵥ (fun _ => 1))) := by
  refine ⟨Matrix.PosSemidef.zero, ?_⟩
  norm_num [sqNorm, Qatlib.Foundations.PureStateMath.Inner,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]

/-- The complete eigenvalue list contains a mode strictly above the test cutoff. -/
def eigenTwo : Fin 2 → ℝ := ![1, 2]

/-- The full operator has a genuine high mode, so a global spectral bound would be false. -/
theorem highModePresent : ∃ i, (1 : ℝ) < eigenTwo i := by
  exact ⟨1, by norm_num [eigenTwo]⟩

/-- The identity frame diagonalizes the actual rank-one perturbed matrix. -/
theorem lowEigenframe :
    (diagTwo + Matrix.vecMulVec witnessTwo (fun i => star (witnessTwo i))) *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i => (eigenTwo i : ℂ)) := by
  simp only [Matrix.mul_one, Matrix.one_mul]
  ext i j
  change diagTwo i j +
    Matrix.vecMulVec witnessTwo (fun r => star (witnessTwo r)) i j = _
  fin_cases i <;> fin_cases j <;>
    norm_num [diagTwo, witnessTwo, eigenTwo,
      Matrix.vecMulVec_apply, Matrix.diagonal_apply]

/-- The actual expansion kills the high mode while leaving the unit low mode present. -/
theorem lowSupport : ∀ i, (1 : ℝ) < eigenTwo i → witnessTwo i = 0 := by
  intro i hi
  fin_cases i
  · norm_num [eigenTwo] at hi
  · rfl

/-- The corrected low-spectral endpoint applies although the complete spectrum exceeds the cutoff. -/
theorem lowEndpoint :
    ‖Qatlib.Foundations.PureStateMath.Inner witnessTwo witnessTwo‖ ^ 2 ≤ sqNorm witnessTwo := by
  have hover : (1 : ℝ) * sqNorm witnessTwo ≤
      ‖Qatlib.Foundations.PureStateMath.Inner witnessTwo witnessTwo‖ ^ 2 := by
    norm_num [sqNorm, witnessTwo, Qatlib.Foundations.PureStateMath.Inner,
      dotProduct, Fin.sum_univ_two]
  have hn : ∀ i, 0 ≤ eigenTwo i := by intro i; fin_cases i <;> norm_num [eigenTwo]
  have h := psdLowGap diagTwo diagTwoPsd witnessTwo witnessTwo 1 witnessNonzero
    witnessKernel hover (1 : Matrix (Fin 2) (Fin 2) ℂ) eigenTwo (by simp)
    lowEigenframe hn 1 witnessTwo lowSupport witnessTwo (by simp)
  simpa only [one_mul, one_pow] using h

end QatlibTests.SpanGapTests
