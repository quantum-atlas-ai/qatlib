/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExpSpeedup10.MainResults.UniformMean
public import Qatlib.Papers.ExpSpeedup10.MainResults.Dispersion

@[expose] public section


/-! # Independent-sign source regressions

These check a genuinely complex, off-diagonal unitary, exact old source type,
empty-sign-space boundary, and failure without unitarity.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators Matrix
open Qatlib.Foundations.ProbabilityCore.Concentration.SignMoments
open Qatlib.Papers.ExpSpeedup10.MainResults.UniformMean
open Qatlib.Papers.ExpSpeedup10.MainResults.Model

namespace QatlibTests.UniformMean

/-- An empty coordinate space has one actual sign function and zero energy. -/
theorem emptyMoment :
    (∑ f : Fin 0 → Bool, ‖∑ i : Fin 0, rSign (f i) * (0 : ℂ)‖ ^ 2) = 0 := by
  simp

/-- Complex phases are conjugated correctly in the finite second moment. -/
theorem phaseMoment :
    (∑ f : Fin 2 → Bool, ‖∑ i : Fin 2, rSign (f i) * (![1, Complex.I] i)‖ ^ 2) =
      8 := by
  have h := normMoment (![1, Complex.I] : Fin 2 → ℂ)
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

/-- A nontrivial off-diagonal complex unitary used to check the source bridge. -/
def phaseSwap : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 1, 0]

/-- The regression matrix satisfies the actual row-unitarity premise. -/
theorem swapUnitary : phaseSwap * phaseSwapᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseSwap, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

/-- The exact actual-source mean is one half for the nontrivial complex matrix. -/
theorem sourceHalf : sourceUniformMean phaseSwap = 1 / 2 := by
  simpa using uniformMean (by decide : 0 < 2) phaseSwap swapUnitary

/-- The complete literal old Proposition II.1(i) interface is preserved. -/
theorem originalType {N : ℕ} (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U * Uᴴ = 1) : sourceUniformMean U = (N : ℝ)⁻¹ :=
  uniformMean hN U hU

/-- Arbitrary matrices cannot satisfy the unitary conclusion. -/
theorem zeroRejected :
    sourceUniformMean (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠ (1 : ℝ)⁻¹ := by
  norm_num [sourceUniformMean, sourceAcceptance]

end QatlibTests.UniformMean
