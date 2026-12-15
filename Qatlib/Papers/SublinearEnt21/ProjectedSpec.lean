/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Entropy.SpectralEntropy.Spectrum
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Purified access and multiplicative entropy estimates

[GurEtAl2021SublinearEntropy], Theorem 2, Equation (2.9), Section 3.3 and
Appendix A.2. The dimension-dependent singular-value scale and the
combination of heavy- and light-weight estimates are checked. The projected
unitary, estimation subroutines and query bounds are external.
-/

@[expose] public section

namespace Qatlib.Papers.SublinearEnt21.ProjectedSpec

open Qatlib.Concepts.SpectralEntropy.Spectrum
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open scoped BigOperators

/-- Purified input in the ambient `n × n` workspace, with the spectral
promises needed by the estimator. The inverse query is the group inverse. -/
structure PurifiedSpectrum {n : Nat} (target : DensityOperator n) where
  spectrum : EigenSpectrum n
  zeroLabel : Fin n × Fin n
  preparation : Matrix.unitaryGroup (Fin n × Fin n) ℂ
  systemBasis : Fin n → QState (Fin n)
  environmentBasis : Fin n → QState (Fin n)
  systemOrthonormal : ∀ i j, Inner (systemBasis i) (systemBasis j) = if i = j then 1 else 0
  environmentOrthonormal : ∀ i j,
    Inner (environmentBasis i) (environmentBasis j) = if i = j then 1 else 0
  prepares : ∀ x : Fin n × Fin n, preparation.val x zeroLabel =
    ∑ i, (Real.sqrt (spectrum.value i) : ℂ) * systemBasis i x.1 * environmentBasis i x.2
  reduces : PartialTrace (outerProduct (fun x => preparation.val x zeroLabel)) =
    target.val
  spectralDecomposition : target.val = ∑ i, (spectrum.value i : ℂ) • outerProduct (systemBasis i)

/-- The ideal projected singular value in Appendix A.2 for a spectral label. -/
noncomputable def scaledSingularValue {n : Nat} (spectrum : EigenSpectrum n) (i : Fin n) : ℝ :=
  Real.sqrt (spectrum.value i / n)

/-- The squared projected value is the eigenvalue divided by the ambient dimension. -/
theorem scaled_singular_sq {n : Nat} (spectrum : EigenSpectrum n) (i : Fin n) :
    scaledSingularValue spectrum i ^ 2 = spectrum.value i / n :=
  Real.sq_sqrt (div_nonneg (spectrum.nonnegative i) (Nat.cast_nonneg n))

/-- Rescaling the squared singular value recovers its eigenvalue.
The divisor is the ambient dimension even for a low-rank spectrum. -/
theorem eigenvalue_eq_dimension_mul_singular_sq {n : Nat} (spectrum : EigenSpectrum n)
    (i : Fin n) : spectrum.value i = n * scaledSingularValue spectrum i ^ 2 := by
  have positive : 0 < n := (support_rank_pos spectrum).trans_le (support_rank_le_dimension spectrum)
  have nonzero : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr positive)
  rw [scaled_singular_sq]
  field_simp [nonzero]

/-- The squared singular-value mass of the projected block is `1/n`. -/
theorem sum_scaled_singular_sq {n : Nat} (spectrum : EigenSpectrum n) :
    (∑ i, scaledSingularValue spectrum i ^ 2) = 1 / n := by
  simp only [scaled_singular_sq]
  rw [← Finset.sum_div, spectrum.total]

/-- Additive singular-value error implies a bound on the reconstructed
eigenvalue provided the compared singular values are contractions. -/
theorem eigenvalue_error_of_singular_error {n : Nat} (spectrum : EigenSpectrum n) (i : Fin n)
    {estimate ε : ℝ} (estimateLo : 0 ≤ estimate) (estimateHi : estimate ≤ 1)
    (trueHi : scaledSingularValue spectrum i ≤ 1)
    (precision : |estimate - scaledSingularValue spectrum i| ≤ ε) :
    |n * estimate ^ 2 - spectrum.value i| ≤ 2 * n * ε := by
  have h₀ := Real.sqrt_nonneg (spectrum.value i / n)
  change 0 ≤ scaledSingularValue spectrum i at h₀
  have factorization : (n : ℝ) * estimate ^ 2 - n * scaledSingularValue spectrum i ^ 2 =
      n * ((estimate - scaledSingularValue spectrum i) *
        (estimate + scaledSingularValue spectrum i)) := by ring
  rw [eigenvalue_eq_dimension_mul_singular_sq spectrum i, factorization, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (add_nonneg estimateLo h₀)]
  have bound : |estimate - scaledSingularValue spectrum i| *
      (estimate + scaledSingularValue spectrum i) ≤ ε * 2 :=
    mul_le_mul precision (by linarith) (add_nonneg estimateLo h₀)
      ((abs_nonneg _).trans precision)
  calc
    _ ≤ n * (ε * 2) := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n)
    _ = _ := by ring

/-- A multiplicative estimate of a positive entropy as in Equation (2.5). -/
def MultiplicativeEstimate (value estimate factor : ℝ) : Prop :=
  value / factor ≤ estimate ∧ estimate ≤ factor * value

/-- The positive-entropy input regime stated in Theorem 2. -/
def HighEntropyPromise {n : Nat} (spectrum : EigenSpectrum n) (γ η : ℝ) : Prop :=
  1 < γ ∧ 0 < η ∧ 3 * γ + 4 / η < entropy spectrum

/-- Exact shape of the bounds from combining the heavy estimate and the light
surrogate in Equations (3.30)–(3.36). Bounds on the sub-estimates and the light
surrogate are supplied as hypotheses. -/
theorem combine_entropy_bounds {heavy light heavyEstimate lightEstimate lightProxy γ c ε : ℝ}
    (factor : 1 ≤ γ) (heavyNonnegative : 0 ≤ heavy)
    (heavyLower : heavy - ε ≤ heavyEstimate) (heavyUpper : heavyEstimate ≤ γ * heavy + ε)
    (proxyLower : (light - c) / γ ≤ lightProxy) (proxyUpper : lightProxy ≤ γ * light)
    (lightLower : lightProxy - ε ≤ lightEstimate) (lightUpper : lightEstimate ≤ lightProxy + ε) :
    (heavy + light) / γ - 2 * ε - c / γ ≤ heavyEstimate + lightEstimate ∧
      heavyEstimate + lightEstimate ≤ γ * (heavy + light) + 2 * ε := by
  have positive : 0 < γ := by linarith
  have scaledHeavy : heavy / γ ≤ heavy :=
    (div_le_iff₀ positive).mpr (by nlinarith)
  rw [add_div]
  constructor
  · rw [sub_div] at proxyLower
    linarith
  · linarith

/-- The dimension and precision profile of Theorem 2, before hidden factors. -/
noncomputable def queryProfile (n : Nat) (γ η : ℝ) : ℝ :=
  Real.sqrt n * (n : ℝ) ^ ((1 + η) / (2 * γ ^ 2))

/-- The exact form of the ambient-dimension penalty for positive dimension. -/
theorem query_profile_eq_rpow {n : Nat} (positive : 0 < n) (γ η : ℝ) :
    queryProfile n γ η = (n : ℝ) ^ ((1 : ℝ) / 2 + (1 + η) / (2 * γ ^ 2)) := by
  rw [queryProfile, Real.sqrt_eq_rpow, Real.rpow_add (Nat.cast_pos.mpr positive)]

end Qatlib.Papers.SublinearEnt21.ProjectedSpec
