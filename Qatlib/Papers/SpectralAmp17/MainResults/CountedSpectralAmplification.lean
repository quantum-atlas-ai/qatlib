/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Transforms.SignalPrimitive.HermitianQSVT
import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

/-!
# Counted spectral amplification of Hermitian encodings

For [LowChuang2017SpectralAmp], Theorems 2–4, we use unitary encodings
with a common input and output isometry. Real-part QSVT compiles a bounded
parity polynomial into a word over the branchwise oracle and its adjoint.
The query count is the polynomial degree budget, and the error bounds use the
operator norm induced by the Euclidean norm.

For linear amplification and low-energy amplification, Weierstrass approximation
gives a finite degree independent of the matrix dimension and entries. These
existence results leave the paper's quantitative degree bounds and primitive
gate estimates open.

[arXiv:1707.05391v1](https://arxiv.org/abs/1707.05391v1)
-/

set_option autoImplicit false

open Matrix Polynomial
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open scoped Classical Matrix.Norms.L2Operator

namespace Qatlib.Papers.SpectralAmp17.MainResults.CountedSpectralAmplification

variable {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

/-- A compiled encoding of `B` on one extra branch qubit, with exactly `d` oracle or
adjoint calls and `d + 1` gate instructions. An oracle instruction acts as the identity on
the branch qubit and as `U` or its adjoint on the original register. -/
def HasCountedEncoding (B : Matrix S S ℂ) (U : Matrix K K ℂ) (F : Matrix K S ℂ)
    (d : ℕ) : Prop :=
  ∃ word : List (AdjointStep (Bool × K)),
    ProjectedUnitaryEncoding B (evaluate (parallelOracle U) word)
      (averageFrame F) (averageFrame F) ∧
    adjointQueryCount word = d ∧ adjointGateCount word = d + 1

/-- A bounded real polynomial with matching parity is realized by a unitary QSVT word with
exactly the requested number of oracle or adjoint calls. The compressed block is the algebraic
polynomial evaluation on the Hermitian signal. This gives the polynomial transform in
[LowChuang2017SpectralAmp], Theorem 4, with gate instructions counted as whole matrices. -/
theorem counted_polynomial_transform {A : Matrix S S ℂ} {U : Matrix K K ℂ}
    {F : Matrix K S ℂ} (hA : A.IsHermitian) (henc : ProjectedUnitaryEncoding A U F F)
    (p : Polynomial ℝ) (d : ℕ) (hdeg : p.degree ≤ (d : WithBot ℕ))
    (hpar : HasRealParity d p) (hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) :
    HasCountedEncoding (aeval A (p.map Complex.ofRealHom)) U F d := by
  obtain ⟨base, zs, hbase, hzs, hlen, hp, _⟩ := exists_phases_of_bounded hdeg hpar hunit
  have hreal : realPartPolynomial (responseP base zs) = p.map Complex.ofRealHom := by
    unfold realPartPolynomial
    change (2 : ℂ)⁻¹ •
      (responseP base zs +
        Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis.conjugatePolynomial
          (responseP base zs)) = _
    rw [hp, Polynomial.C_mul', smul_smul]
    norm_num
  have hcounts := hermitianResponseWord_counts F d base zs hlen
  refine ⟨hermitianResponseWord F d base zs, ?_, hcounts.1, hcounts.2⟩
  unfold hermitianResponseWord
  split_ifs with hodd
  · rw [evaluate_compileRealPartQSVT]
    have h := realPartQSVT_odd_projectedEncoding henc hbase zs hzs (by simpa [hlen] using hodd)
    rw [hreal, hermitian_dilation_polynomial_odd A hA p d hpar hodd] at h
    exact h
  · have heven : d % 2 = 0 := by omega
    rw [evaluate_swapQueries, parallelOracle_adjoint, evaluate_compileRealPartQSVT]
    have h := realPartQSVT_even_right_projectedEncoding henc hbase zs hzs
      (by simpa [hlen] using heven)
    rw [hreal, hermitian_dilation_polynomial_even A hA p d hpar heven] at h
    exact h

/-- Odd symmetrization of a Weierstrass approximant, followed by rescaling, preserves the
unit bound and approximates a continuous odd target to any positive tolerance. -/
private theorem exists_bounded_odd_approximation (f : ℝ → ℝ) (hf : Continuous f)
    (hodd : ∀ x, f (-x) = -f x) (hunit : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Polynomial ℝ) (d : ℕ), 0 < d ∧ p.degree ≤ (d : WithBot ℕ) ∧
      HasRealParity d p ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x - f x| ≤ ε := by
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨q, hq⟩ :=
    exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn δ hδ
  let p := C ((2 * (1 + δ))⁻¹) * (q - q.comp (-X))
  have heval (x : ℝ) : p.eval x = (q.eval x - q.eval (-x)) / (2 * (1 + δ)) := by
    simp [p, div_eq_mul_inv, mul_comm]
  let d := 2 * (p.natDegree / 2) + 1
  have hd : Odd d := ⟨p.natDegree / 2, rfl⟩
  refine ⟨p, d, by dsimp [d]; omega, ?_, ?_, ?_⟩
  · exact p.degree_le_natDegree.trans (by exact_mod_cast (show p.natDegree ≤ d by dsimp [d]; omega))
  · unfold HasRealParity
    rw [hd.neg_one_pow, C_neg, C_1, neg_one_mul]
    apply Polynomial.funext
    intro x
    simp only [eval_comp, eval_neg, eval_X, heval, neg_neg]
    ring
  · have hpoint (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
        |(q.eval x - q.eval (-x)) / 2 - f x| ≤ δ := by
      have h₁ := hq x hx
      have h₂ := hq (-x) (show -x ∈ Set.Icc (-1 : ℝ) 1 from
        ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      rw [hodd] at h₂
      exact abs_le.mpr ⟨by linarith [(abs_lt.mp h₁).1, (abs_lt.mp h₂).2],
        by linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1]⟩
    have hden : 0 < 1 + δ := by linarith
    have hscaled (x : ℝ) : p.eval x = ((q.eval x - q.eval (-x)) / 2) / (1 + δ) := by
      rw [heval, div_div]
    constructor
    · intro x hx
      rw [hscaled, abs_div, abs_of_pos hden, div_le_one hden]
      have h := abs_add_le ((q.eval x - q.eval (-x)) / 2 - f x) (f x)
      rw [sub_add_cancel] at h
      linarith [hpoint x hx, hunit x]
    · intro x hx
      rw [hscaled, div_sub' hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have h := abs_add_le ((q.eval x - q.eval (-x)) / 2 - f x) (-(δ * f x))
      rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos hδ] at h
      have heq : (q.eval x - q.eval (-x)) / 2 - (1 + δ) * f x =
          (q.eval x - q.eval (-x)) / 2 - f x - δ * f x := by ring
      rw [heq]
      calc
        _ ≤ |(q.eval x - q.eval (-x)) / 2 - f x| + δ * |f x| := h
        _ ≤ δ + δ * 1 := add_le_add (hpoint x hx)
          (mul_le_mul_of_nonneg_left (hunit x) hδ.le)
        _ ≤ ε * (1 + δ) := by dsimp [δ]; nlinarith [sq_nonneg ε]

/-- For a normalized Hermitian encoding with spectrum in `[-Γ, Γ]`, a counted
unitary word encodes a matrix at spectral distance at most `ε` from `A / (2Γ)`.
The same polynomial and positive query count work for all signals at fixed `Γ, ε`.
This proves the accuracy and finite-word part of [LowChuang2017SpectralAmp],
Theorem 2, with `Γ = Λ / α`. -/
theorem uniform_spectral_amplification (Γ ε : ℝ) (hΓ : 0 < Γ) (hε : 0 < ε) :
    ∃ (p : Polynomial ℝ) (d : ℕ), 0 < d ∧
      ∀ {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
        {A : Matrix S S ℂ} {U : Matrix K K ℂ} {F : Matrix K S ℂ},
        A.IsHermitian → ProjectedUnitaryEncoding A U F F → ‖A‖ ≤ Γ →
          HasCountedEncoding (aeval A (p.map Complex.ofRealHom)) U F d ∧
          ‖aeval A (p.map Complex.ofRealHom) - ((2 * Γ : ℝ)⁻¹ : ℂ) • A‖ ≤ ε := by
  let f := fun x : ℝ => (min Γ (max (-Γ) x)) / (2 * Γ)
  have hf : Continuous f := (continuous_const.min (continuous_const.max continuous_id)).div_const _
  have hodd (x : ℝ) : f (-x) = -f x := by
    dsimp [f]
    rcases le_total x (-Γ) with hx | hx
    · rw [max_eq_left hx, min_eq_right (by linarith : -Γ ≤ Γ),
        max_eq_right (by linarith : -Γ ≤ -x), min_eq_left (by linarith : Γ ≤ -x), neg_div, neg_neg]
    rcases le_total Γ x with hx' | hx'
    · rw [max_eq_left (by linarith : -x ≤ -Γ), min_eq_right (by linarith : -Γ ≤ Γ),
        max_eq_right hx, min_eq_left hx', neg_div]
    · rw [max_eq_right (by linarith : -Γ ≤ -x), min_eq_right (by linarith : -x ≤ Γ),
        max_eq_right hx, min_eq_right hx', neg_div]
  have hunit (x : ℝ) : |f x| ≤ 1 := by
    have hden : 0 < 2 * Γ := by positivity
    dsimp [f]
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    exact abs_le.mpr ⟨le_trans (by linarith : -(2 * Γ) ≤ -Γ)
      (le_min (by linarith) (le_max_left _ _)), (min_le_left _ _).trans (by linarith)⟩
  obtain ⟨p, d, hd, hdeg, hpar, hb, herr⟩ := exists_bounded_odd_approximation f hf hodd hunit hε
  refine ⟨p, d, hd, ?_⟩
  intro K S _ _ _ _ A U F hA henc hn
  refine ⟨counted_polynomial_transform hA henc p d hdeg hpar hb, ?_⟩
  rw [← hermitian_spectral_polynomial_evaluation S A hA p]
  have ht : ((2 * Γ : ℝ)⁻¹ : ℂ) • A =
      hermitianFunction A hA (fun x => (x / (2 * Γ) : ℝ)) := by
    unfold hermitianFunction
    apply eq_spectralDiagonal_of_action
    intro i
    rw [map_smul, LinearMap.smul_apply, orderedHermitianBasis_action, smul_smul]
    congr 1
    push_cast
    ring
  rw [ht]
  apply spectralDiagonal_error_le _ _ _ hε.le
  intro i
  let x := orderedHermitianValues hA i
  have hx : |x| ≤ Γ := by
    have h := Matrix.l2_opNorm_mulVec A (orderedHermitianBasis hA i)
    change ‖A.toEuclideanLin (orderedHermitianBasis hA i)‖ ≤ ‖A‖ * ‖orderedHermitianBasis hA i‖ at h
    rw [orderedHermitianBasis_action, norm_smul, (orderedHermitianBasis hA).norm_eq_one,
      mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans hn
  have hfx : f x = x / (2 * Γ) := by
    dsimp [f]
    rw [max_eq_right (abs_le.mp hx).1, min_eq_right (abs_le.mp hx).2]
  have h := herr x (hermitian_encoding_spectrum_interval A hA U F henc i)
  rw [hfx] at h
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

/-- The spectral projector onto eigenvalues of a normalized Hermitian signal in
`[-1, -1 + Δ]`. -/
noncomputable def lowEnergyProjector (A : Matrix S S ℂ) (hA : A.IsHermitian) (Δ : ℝ) :
    Matrix S S ℂ :=
  hermitianFunction A hA (fun x => if x ∈ Set.Icc (-1 : ℝ) (-1 + Δ) then 1 else 0)

omit [DecidableEq S] in
/-- Multiplication of two matrices diagonal in the same orthonormal basis multiplies their
spectral coefficients pointwise. -/
private theorem spectral_diagonal_mul {J : Type*} [Fintype J] [DecidableEq J]
    (b : OrthonormalBasis J ℂ (EuclideanSpace ℂ S)) (f g : J → ℂ) :
    spectralDiagonal b f * spectralDiagonal b g = spectralDiagonal b (fun i => f i * g i) := by
  unfold spectralDiagonal
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basisColumns b)ᴴ, basisColumns_adjoint_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal f), Matrix.diagonal_mul_diagonal]

/-- A counted unitary word approximates the affine amplification of the low-energy spectrum
with spectral error at most `ε` after compression to the spectral projector. The polynomial
and positive query count depend only on `Δ, ε`. The affine target uses the normalized signal
`A = H / α` and output scale `Δα` of [LowChuang2017SpectralAmp], Theorem 3. -/
theorem low_energy_spectral_amplification (Δ ε : ℝ) (hΔ : 0 < Δ) (hΔ₁ : Δ < 1) (hε : 0 < ε) :
    ∃ (p : Polynomial ℝ) (d : ℕ), 0 < d ∧
      ∀ {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
        {A : Matrix S S ℂ} {U : Matrix K K ℂ} {F : Matrix K S ℂ},
        ∀ (hA : A.IsHermitian), ProjectedUnitaryEncoding A U F F →
          HasCountedEncoding (aeval A (p.map Complex.ofRealHom)) U F d ∧
          let P := lowEnergyProjector A hA Δ
          let target := hermitianFunction A hA (fun x => ((x + 1 - Δ) / Δ : ℝ))
          ‖P * (aeval A (p.map Complex.ofRealHom) - target) * P‖ ≤ ε := by
  let ramp := fun x : ℝ => min 1 (max 0 ((x - (1 - Δ)) / Δ))
  let f := fun x : ℝ => ramp x - ramp (-x)
  have hr : Continuous ramp :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have hf : Continuous f := hr.sub (hr.comp continuous_neg)
  have hodd (x : ℝ) : f (-x) = -f x := by simp [f, neg_sub]
  have hrange (x : ℝ) : ramp x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hunit (x : ℝ) : |f x| ≤ 1 :=
    abs_le.mpr ⟨by dsimp [f]; linarith [(hrange x).1, (hrange (-x)).2],
      by dsimp [f]; linarith [(hrange x).2, (hrange (-x)).1]⟩
  have hband (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) (-1 + Δ)) : f x = (x + 1 - Δ) / Δ := by
    have hzero : (x - (1 - Δ)) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by linarith [hx.2]) hΔ.le
    have hlow : 0 ≤ (-x - (1 - Δ)) / Δ :=
      div_nonneg (by linarith [hx.2]) hΔ.le
    have hhigh : (-x - (1 - Δ)) / Δ ≤ 1 :=
      (div_le_one hΔ).mpr (by linarith [hx.1])
    dsimp [f, ramp]
    rw [max_eq_left hzero, min_eq_right zero_le_one, max_eq_right hlow, min_eq_right hhigh]
    ring
  obtain ⟨p, d, hd, hdeg, hpar, hb, herr⟩ := exists_bounded_odd_approximation f hf hodd hunit hε
  refine ⟨p, d, hd, ?_⟩
  intro K S _ _ _ _ A U F hA henc
  refine ⟨counted_polynomial_transform hA henc p d hdeg hpar hb, ?_⟩
  dsimp only
  rw [← hermitian_spectral_polynomial_evaluation S A hA p]
  unfold lowEnergyProjector hermitianFunction
  rw [spectralDiagonal_sub, spectral_diagonal_mul, spectral_diagonal_mul]
  apply spectralDiagonal_norm_le _ _ hε.le
  intro i
  let x := orderedHermitianValues hA i
  change ‖(if x ∈ Set.Icc (-1 : ℝ) (-1 + Δ) then (1 : ℂ) else 0) *
    (((p.eval x : ℝ) : ℂ) - ((x + 1 - Δ) / Δ : ℝ)) *
    (if x ∈ Set.Icc (-1 : ℝ) (-1 + Δ) then (1 : ℂ) else 0)‖ ≤ ε
  split_ifs with hx
  · rw [one_mul, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← hband x hx]
    exact herr x (hermitian_encoding_spectrum_interval A hA U F henc i)
  · simpa using hε.le

end Qatlib.Papers.SpectralAmp17.MainResults.CountedSpectralAmplification
