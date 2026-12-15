/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Classes.CountingClasses.ClassTransport.LinearOpticsComplexityModelsDefs
public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.HaarTail
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Gram spectra and truncated Haar densities

In [LinearOptics10], §5.1, the density of a truncated Haar unitary has a normalization
constant. We expose the prefactor to describe the error for an arbitrary choice.
Only a normalized density gives the probability law used in the comparison.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
namespace Qatlib.Papers.LinearOptics10.StockmeyerSrc.CoherentModel
open Qatlib.Concepts.CountingClasses.ClassTransport
open Qatlib.Papers.LinearOptics10.StockmeyerSrc.HaarTail

/-- Largest eigenvalue of `X†X`: the paper's `λ_max(X)`. -/
noncomputable def lambdaMaxSq {n : ℕ} (X : Fin n → Fin n → ℂ) : ℝ :=
  sSup (Set.range (Matrix.IsHermitian.eigenvalues
    (Matrix.isHermitian_conjTranspose_mul_self (Matrix.of X))))

/-- The `n` eigenvalues `λ_1,…,λ_n` of `X†X`, used in Réffy's density. -/
noncomputable def eigVals {n : ℕ} (X : Fin n → Fin n → ℂ) : Fin n → ℝ :=
  Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self (Matrix.of X))

/-- The Gaussian tail mass `g_tail = Pr_{X∼𝒢^{n×n}}[λ_max(X) > k]` (p. 38). -/
noncomputable def gTail (n : ℕ) (k : ℝ) : ℝ :=
  ∫ X : Fin n → Fin n → ℂ,
    (if k < lambdaMaxSq X then (1 : ℝ) else 0) * loGaussianMatDensity n X
    ∂volume

/-- Réffy's density of the truncated Haar-unitary ensemble `S_{m,n}` (equation
(4)), with the normalization constant `c_{m,n}` kept as a parameter. -/
noncomputable def reffyDensity (c : ℕ → ℕ → ℝ) (m n : ℕ)
    (X : Fin n → Fin n → ℂ) : ℝ :=
  c m n * ∏ i : Fin n,
    (if eigVals X i ≤ (m : ℝ) then (1 - eigVals X i / (m : ℝ)) ^ (m - 2 * n)
      else 0)

/-- Integral of the absolute density difference on the spectral head. -/
noncomputable def deltaHeadTilde (c : ℕ → ℕ → ℝ) (m n : ℕ) (k : ℝ) : ℝ :=
  ∫ X : Fin n → Fin n → ℂ in {X | lambdaMaxSq X ≤ k},
    |loGaussianMatDensity n X - reffyDensity c m n X| ∂volume

/-- Sum of the head error and the two tail terms at the logarithmic cutoff.
For normalized densities this decomposition gives an upper bound by the triangle inequality. -/
noncomputable def truncDistance (c : ℕ → ℕ → ℝ) (m n : ℕ) (δ : ℝ) : ℝ :=
  deltaHeadTilde c m n (6 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ))
    + gTail n (6 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ))
    + sTail m n (6 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) / δ))

end Qatlib.Papers.LinearOptics10.StockmeyerSrc.CoherentModel
