/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GevreyGrad19.MainResults.Model.GevreyGradDefinitions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Phase-state linearization

[Cornelissen2019], Lemma 3.11, compares a phase-encoded smoothed function on a
finite grid with its linear approximation. The constant affine offset is removed
by an explicit unit phase, and the mean squared residual bounds the squared
Euclidean distance between the resulting unit vectors.

For an implemented unit state, a separate estimate converts the ancilla-zero
compression error to full-state error. Its square-root dependence accounts for
possible amplitude outside the ancilla-zero subspace. The smoothing and
compression error bounds are inputs.

[Fixed preprint](https://arxiv.org/pdf/1909.13528v1#page=33)
-/

@[expose] public section

open scoped BigOperators InnerProductSpace
open Qatlib.Papers.GevreyGrad19.MainResults (idealStateVec uniformMean)

namespace Qatlib.Papers.GevreyGrad19.MainResults

variable {ι : Type*} [Fintype ι]

/-- The unit complex phase encoding a real angle. -/
noncomputable def scalarPhase (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

/-- Multiplication of phases adds their angles. -/
theorem scalarPhase_add (a b : ℝ) : scalarPhase (a + b) = scalarPhase a * scalarPhase b := by
  simp only [scalarPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- A phase has unit modulus. -/
theorem norm_scalarPhase (a : ℝ) : ‖scalarPhase a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal a

/-- A uniformly weighted, phase-encoded Euclidean vector on the grid. -/
noncomputable def phaseState (θ : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * scalarPhase (θ i))

/-- Each grid coefficient is a complex phase divided by the square root of the grid size. -/
theorem phaseState_apply (θ : ι → ℝ) (i : ι) :
    phaseState θ i = (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * scalarPhase (θ i) :=
  rfl

/-- A finite computational grid gives the existing ideal phase state in Euclidean norm. -/
theorem phaseState_eq_idealStateVec (n d : ℕ) (θ : Fin (2 ^ (n * d)) → ℝ) :
    phaseState θ = WithLp.toLp 2 (idealStateVec n d θ) := by
  ext i
  simp only [phaseState_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- The squared modulus of the uniform coefficient is the reciprocal grid size. -/
private theorem uniformCoefficient_sq :
    ‖(((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_pow, Real.sq_sqrt (by positivity)]

/-- On a nonempty grid, the uniform phase vector is a unit state. -/
theorem norm_phaseState [Nonempty ι] (θ : ι → ℝ) : ‖phaseState θ‖ = 1 := by
  have hCard : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp only [phaseState_apply, norm_mul, norm_scalarPhase, mul_one, uniformCoefficient_sq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hCard, one_pow]

/-- Shifting all angles by one constant multiplies the state by the corresponding global phase. -/
theorem phaseState_add_const (a : ℝ) (θ : ι → ℝ) :
    phaseState (fun i => a + θ i) = scalarPhase a • phaseState θ := by
  ext i
  simp only [phaseState_apply, scalarPhase_add, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The chord length between two unit phases is bounded by the real angle difference. -/
private theorem norm_scalarPhase_sub_le (a b : ℝ) : ‖scalarPhase a - scalarPhase b‖ ≤ ‖a - b‖ := by
  have h : scalarPhase a - scalarPhase b = scalarPhase b * (scalarPhase (a - b) - 1) := by
    rw [mul_sub, mul_one, ← scalarPhase_add, add_sub_cancel]
  rw [h, norm_mul, norm_scalarPhase, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The squared Euclidean distance between uniform phase states is bounded by
the mean squared angle difference. -/
theorem norm_phaseState_sub_sq_le (θ η : ι → ℝ) :
    ‖phaseState θ - phaseState η‖ ^ 2 ≤
      uniformMean Finset.univ (fun i => (θ i - η i) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold uniformMean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [PiLp.sub_apply, phaseState_apply, phaseState_apply, ← mul_sub, norm_mul, mul_pow,
    uniformCoefficient_sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs (θ i - η i)]
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).2
    (norm_scalarPhase_sub_le (θ i) (η i))

/-- Removing the phase of the affine offset bounds the squared state error by
the mean squared linearization residual times the square of the phase scale. -/
theorem phase_aligned_error_sq_le (signal linear : ι → ℝ) (scale offset : ℝ) :
    ‖scalarPhase (-(scale * offset)) • phaseState (fun i => scale * signal i) -
        phaseState (fun i => scale * linear i)‖ ^ 2 ≤
      scale ^ 2 * uniformMean Finset.univ (fun i => (signal i - offset - linear i) ^ 2) := by
  rw [← phaseState_add_const]
  refine (norm_phaseState_sub_sq_le _ _).trans_eq ?_
  unfold uniformMean
  simp_rw [show ∀ i, -(scale * offset) + scale * signal i - scale * linear i =
      scale * (signal i - offset - linear i) by intro i; ring, mul_pow, ← Finset.mul_sum]
  ring

/-- The grid residual budget of Lemma 3.10 gives the phase alignment cost of
at most one twelfth in the proof of Lemma 3.11. -/
theorem phase_aligned_error_le_twelfth (signal linear : ι → ℝ) (scale offset : ℝ)
    (hScale : 0 < scale)
    (hMean : uniformMean Finset.univ (fun i => (signal i - offset - linear i) ^ 2) ≤
      1 / (144 * scale ^ 2)) :
    ‖scalarPhase (-(scale * offset)) • phaseState (fun i => scale * signal i) -
        phaseState (fun i => scale * linear i)‖ ≤ 1 / 12 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
  calc
    _ ≤ scale ^ 2 * uniformMean Finset.univ (fun i => (signal i - offset - linear i) ^ 2) :=
      phase_aligned_error_sq_le signal linear scale offset
    _ ≤ scale ^ 2 * (1 / (144 * scale ^ 2)) :=
      mul_le_mul_of_nonneg_left hMean (sq_nonneg _)
    _ = (1 / 12 : ℝ) ^ 2 := by field_simp [hScale.ne']; ring

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For unit states, an error bound on the ancilla-zero compression controls the
full squared distance by twice the compression error. -/
theorem compressed_state_error_sq_le (embed : EuclideanSpace ℂ ι →ₗᵢ[ℂ] K)
    (actual : K) (target : EuclideanSpace ℂ ι) (δ : ℝ)
    (hActual : ‖actual‖ = 1) (hTarget : ‖target‖ = 1)
    (hBlock : ‖embed.toContinuousLinearMap.adjoint actual - target‖ ≤ δ) :
    ‖actual - embed target‖ ^ 2 ≤ 2 * δ := by
  have hInner : ‖⟪embed.toContinuousLinearMap.adjoint actual - target, target⟫_ℂ‖ ≤ δ := by
    simpa only [hTarget, mul_one] using
      (norm_inner_le_norm (embed.toContinuousLinearMap.adjoint actual - target) target).trans
        (mul_le_mul_of_nonneg_right hBlock (norm_nonneg _))
  have hRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans hInner)).1
  have hSelf : (⟪target, target⟫_ℂ).re = ‖target‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) target
  rw [inner_sub_left, Complex.sub_re, ContinuousLinearMap.adjoint_inner_left, hSelf,
    hTarget] at hRe
  change -δ ≤ (⟪actual, embed target⟫_ℂ).re - 1 ^ 2 at hRe
  rw [norm_sub_sq (𝕜 := ℂ), hActual, embed.norm_map, hTarget]
  change (1 : ℝ) ^ 2 - 2 * (⟪actual, embed target⟫_ℂ).re + 1 ^ 2 ≤ 2 * δ
  linarith

/-- With a compression error of at most one over 288 and the source grid residual
budget, the implemented state is within one sixth of the embedded linear phase
state after removing the affine offset. -/
theorem implemented_phase_error_le_sixth [Nonempty ι]
    (embed : EuclideanSpace ℂ ι →ₗᵢ[ℂ] K) (actual : K)
    (signal linear : ι → ℝ) (scale offset : ℝ)
    (hActual : ‖actual‖ = 1) (hScale : 0 < scale)
    (hMean : uniformMean Finset.univ (fun i => (signal i - offset - linear i) ^ 2) ≤
      1 / (144 * scale ^ 2))
    (hBlock : ‖embed.toContinuousLinearMap.adjoint actual -
      phaseState (fun i => scale * signal i)‖ ≤ 1 / 288) :
    ‖scalarPhase (-(scale * offset)) • actual - embed (phaseState (fun i => scale * linear i))‖ ≤
      1 / 6 := by
  let χ := phaseState (fun i => scale * signal i)
  let ψ := phaseState (fun i => scale * linear i)
  let p := scalarPhase (-(scale * offset))
  have hImplSq := compressed_state_error_sq_le embed actual χ (1 / 288)
    hActual (norm_phaseState _) hBlock
  have hImpl : ‖actual - embed χ‖ ≤ 1 / 12 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
    norm_num at hImplSq ⊢
    exact hImplSq
  have hGrid : ‖p • χ - ψ‖ ≤ 1 / 12 :=
    phase_aligned_error_le_twelfth signal linear scale offset hScale hMean
  change ‖p • actual - embed ψ‖ ≤ 1 / 6
  calc
    _ = ‖p • (actual - embed χ) + embed (p • χ - ψ)‖ := by
      rw [smul_sub, map_sub, map_smul]
      congr 1
      abel
    _ ≤ ‖p • (actual - embed χ)‖ + ‖embed (p • χ - ψ)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, show ‖p‖ = 1 from norm_scalarPhase _, one_mul, embed.norm_map]
      linarith

end Qatlib.Papers.GevreyGrad19.MainResults
