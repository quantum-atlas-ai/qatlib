/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.FockGamma

@[expose] public section

/-! # Linear optical transition amplitudes

[AaronsonArkhipov2010], Theorem 23 ([arXiv v1, §3.3](https://arxiv.org/html/1011.3245v1#S3.SS3)),
use a mode matrix whose columns give the images of the input modes.
The coefficient implementation substitutes rows, so applying it to the
transpose implements the source convention for every occupation.
-/

namespace Qatlib.Papers.LinearOptics10.StockmeyerSrc

open scoped Matrix
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open FockModel

/-- The repeated-mode permanent equals the unnormalized monomial pairing and the
factorial-scaled normalized Fock amplitude in the column convention. -/
theorem permanent_eq_polynomial_pair_and_amplitude {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℂ) (S T : FockOccupation m n) :
    (occupationMatrix U S T).permanent =
      fockInner (basisCoeff S) (phi Uᵀ (basisCoeff T)) ∧
    fockInner (basisCoeff S) (phi Uᵀ (basisCoeff T)) =
      ((Real.sqrt (occFactorial S : ℝ) * Real.sqrt (occFactorial T : ℝ) : ℝ) : ℂ) *
        fockAmplitude Uᵀ S T := by
  constructor
  · have h : occupationMatrix U S T = (fockSubmatrix Uᵀ T S)ᵀ := by
      simpa only [Matrix.transpose_transpose] using FockGamma.repeatTranspose Uᵀ S T
    rw [h, Matrix.permanent_transpose, FockGamma.permanentSum, FockGamma.basisRead,
      FockExpansion.assignmentPhi]
    exact mul_comm _ _
  · exact FockNormalize.amplitudeNorm Uᵀ S T

end Qatlib.Papers.LinearOptics10.StockmeyerSrc
