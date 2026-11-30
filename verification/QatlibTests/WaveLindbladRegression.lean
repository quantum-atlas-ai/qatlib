/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.WaveLindblad23.Sampling
import Mathlib.Tactic.NormNum

/-!
# Wave matrix simulation regression

The program encodes the two-level lowering jump. The input is concentrated
at the excited system level with a two-dimensional spectator reference.
The regression checks normalization, the reduced dissipator, and a
two-sample bound at nonzero simulation time.
-/

namespace QatlibTests.WaveLindbladRegression

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.WaveMatrixProgram
open Qatlib.Papers.WaveLindblad23
open scoped Matrix ComplexOrder

private def lowering : Operator 2 := fun i j => if i = 0 ∧ j = 1 then 1 else 0

private theorem lowering_normalized : Matrix.trace (loweringᴴ * lowering) = 1 := by
  norm_num [lowering, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]

private def input : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p => if p = (0, 1) then 1 else 0

private theorem input_density : input.PosSemidef ∧ Matrix.trace input = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ if i = (0, 1) then 1 else 0
    split_ifs <;> simp
  · simp [input, Matrix.trace_diagonal]

/-- Vectorization of the lowering jump is a normalized program. -/
example : Matrix.trace (programDensity lowering) = 1 :=
  (program_density_properties lowering lowering_normalized).2

/-- A spectator reference remains present in the exact reduced generator identity. -/
example :
    (dissipator (waveJump (Fin 2) 2) (waveInput lowering input)).traceRight =
      dissipator (liftJump lowering) input :=
  reduced_wave_dissipator (by decide) lowering input

/-- Two fresh copies at total time one give an explicit finite error bound. -/
example :
    matrixDistance ((sampleRun 2 lowering lowering_normalized 1 (by norm_num) 2).map input)
      ((targetChannel 2 lowering 1 (by norm_num)).map input) ≤ sampleCost 2 lowering / 2 := by
  have h := sample_run_error (by decide : 0 < 2) (by decide : 0 < 2)
    lowering lowering_normalized input input_density (by norm_num : (0 : ℝ) ≤ 1)
    (by decide : 0 < 2) (by norm_num : (1 : ℝ) ≤ (2 : ℕ))
  simpa using h

end QatlibTests.WaveLindbladRegression
