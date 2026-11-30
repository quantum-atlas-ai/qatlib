/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Spectral stability for nonnormal matrices

For finite complex matrices with the Euclidean operator norm, we prove the Bauer–Fike
inclusion of [AshidaGongUeda2020], Theorem 2.5, and a unit-vector characterization
of the closed pseudospectrum in Eq. (52). A uniform resolvent difference bound gives
the integrand estimate underlying Eqs. (71)–(73), before contour integration.
The source is [arXiv:2006.01837v1](https://arxiv.org/abs/2006.01837v1).
-/

@[expose] public section

set_option autoImplicit false

open Matrix WithLp
open scoped Matrix.Norms.L2Operator Ring

namespace Qatlib.Papers.NonHermitian20.ResolventBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "toOperator" => (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ))

/-- The Bauer–Fike inclusion for a matrix diagonalized by the invertible matrix `V`.
The condition number of `V` controls the movement of every perturbed eigenvalue for
every complex perturbation `E`, with no diagonalizability hypothesis on the perturbed matrix. -/
theorem bauer_fike (V : (Matrix ι ι ℂ)ˣ) (d : ι → ℂ) :
    ∀ (E : Matrix ι ι ℂ) (z : ℂ),
      z ∈ spectrum ℂ ((V : Matrix ι ι ℂ) * diagonal d * (↑V⁻¹ : Matrix ι ι ℂ) + E) →
      ∃ μ ∈ spectrum ℂ ((V : Matrix ι ι ℂ) * diagonal d * (↑V⁻¹ : Matrix ι ι ℂ)),
        ‖z - μ‖ ≤ (‖(V : Matrix ι ι ℂ)‖ * ‖(↑V⁻¹ : Matrix ι ι ℂ)‖) * ‖E‖ := by
  intro E z hz
  let F : Matrix ι ι ℂ := (↑V⁻¹ : Matrix ι ι ℂ) * E * (V : Matrix ι ι ℂ)
  have hF : ‖F‖ ≤ (‖(V : Matrix ι ι ℂ)‖ * ‖(↑V⁻¹ : Matrix ι ι ℂ)‖) * ‖E‖ := by
    calc
      ‖F‖ ≤ (‖(↑V⁻¹ : Matrix ι ι ℂ)‖ * ‖E‖) * ‖(V : Matrix ι ι ℂ)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = _ := by ring
  have hsim : (V : Matrix ι ι ℂ) * (diagonal d + F) * (↑V⁻¹ : Matrix ι ι ℂ) =
      (V : Matrix ι ι ℂ) * diagonal d * (↑V⁻¹ : Matrix ι ι ℂ) + E := by
    calc
      _ = (V : Matrix ι ι ℂ) * diagonal d * (↑V⁻¹ : Matrix ι ι ℂ) +
          (((V : Matrix ι ι ℂ) * (↑V⁻¹ : Matrix ι ι ℂ)) * E *
            ((V : Matrix ι ι ℂ) * (↑V⁻¹ : Matrix ι ι ℂ))) := by
        dsimp [F]
        noncomm_ring
      _ = _ := by simp
  rw [← hsim, spectrum.units_conjugate] at hz
  by_contra! h
  have hdist (i : ι) : ‖F‖ < ‖z - d i‖ :=
    hF.trans_lt (h (d i) (by
      rw [spectrum.units_conjugate, spectrum_diagonal]
      exact ⟨i, rfl⟩))
  have hne (i : ι) : z - d i ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hdist i))
  let S : Matrix ι ι ℂ := diagonal fun i => z - d i
  let T : Matrix ι ι ℂ := diagonal fun i => (z - d i)⁻¹
  have hST : S * T = 1 := by
    simp [S, T, diagonal_mul_diagonal, hne]
  have hTS : T * S = 1 := by
    simp [S, T, diagonal_mul_diagonal, hne]
  have hS : algebraMap ℂ (Matrix ι ι ℂ) z - diagonal d = S := by
    ext i j
    by_cases hij : i = j <;> simp [S, Algebra.algebraMap_eq_smul_one, one_apply, hij]
  have hsmall : ‖T * F‖ < 1 := by
    apply (norm_mul_le _ _).trans_lt
    have hscalar : ‖(↑‖F‖ : ℂ)‖ = ‖F‖ := by rw [Complex.norm_real, norm_norm]
    dsimp only [T]
    rw [l2_opNorm_diagonal, mul_comm, ← hscalar, ← norm_smul]
    refine (pi_norm_lt_iff zero_lt_one).mpr fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_mul_inv, norm_div, hscalar]
    exact (div_lt_one ((norm_nonneg _).trans_lt (hdist i))).mpr (hdist i)
  apply spectrum.mem_iff.mp hz
  have hfactor : algebraMap ℂ (Matrix ι ι ℂ) z - (diagonal d + F) = S * (1 - T * F) := by
    rw [← sub_sub, hS, mul_sub, mul_one, ← mul_assoc, hST, one_mul]
  rw [hfactor]
  exact (show IsUnit S from ⟨⟨S, T, hST, hTS⟩, rfl⟩).mul (IsUnit.one_sub_of_norm_lt_one hsmall)

/-- The matrix spectral condition is equivalent to a nonzero Euclidean eigenvector. -/
private theorem mem_spectrum_iff_exists_shift_kernel (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧
      toOperator (algebraMap ℂ (Matrix ι ι ℂ) z - A) x = 0 := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hzero⟩
    exact ⟨toLp 2 v, by simpa using hv, by rw [toEuclideanCLM_toLp, hzero, toLp_zero]⟩
  · rintro ⟨x, hx, hzero⟩
    refine ⟨x.ofLp, by simpa using hx, ?_⟩
    simpa only [ofLp_toEuclideanCLM, ofLp_zero] using congrArg ofLp hzero

/-- A point is in the closed pseudospectrum exactly when some Euclidean unit vector
has residual norm at most `ε`. This characterizes the union in Eq. (52) using a
rank-one perturbation whose norm equals the residual norm. -/
theorem closed_pseudospectrum_iff_unit_residual (A : Matrix ι ι ℂ) (z : ℂ) (ε : ℝ) :
    (∃ E : Matrix ι ι ℂ, ‖E‖ ≤ ε ∧ z ∈ spectrum ℂ (A + E)) ↔
      ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧
        ‖toOperator (algebraMap ℂ (Matrix ι ι ℂ) z - A) x‖ ≤ ε := by
  let S := algebraMap ℂ (Matrix ι ι ℂ) z - A
  have hshift (E : Matrix ι ι ℂ) : algebraMap ℂ (Matrix ι ι ℂ) z - (A + E) = S - E := by
    simp [S, sub_sub]
  constructor
  · rintro ⟨E, hE, hz⟩
    obtain ⟨x, hx, hker⟩ := (mem_spectrum_iff_exists_shift_kernel _ _).mp hz
    let y := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hy : ‖y‖ = 1 := by
      simp [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have heq : toOperator S y = toOperator E y := by
      have hyker : toOperator (S - E) y = 0 := by
        dsimp only [y]
        rw [map_smul, ← hshift, hker, smul_zero]
      simpa only [map_sub, _root_.sub_apply, sub_eq_zero] using hyker
    exact ⟨y, hy, by
      rw [heq]
      calc
        ‖toOperator E y‖ ≤ ‖toOperator E‖ * ‖y‖ := (toOperator E).le_opNorm y
        _ = ‖E‖ := by rw [hy, mul_one, l2_opNorm_toEuclideanCLM]
        _ ≤ ε := hE⟩
  · rintro ⟨x, hx, hres⟩
    let r := toOperator S x
    let E := (toOperator).symm (InnerProductSpace.rankOne ℂ r x)
    have hEx : toOperator E x = r := by
      simp [E, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hx]
    refine ⟨E, ?_, (mem_spectrum_iff_exists_shift_kernel _ _).mpr ⟨x, ?_, ?_⟩⟩
    · rw [← l2_opNorm_toEuclideanCLM]
      dsimp only [E]
      rw [StarAlgEquiv.apply_symm_apply, InnerProductSpace.norm_rankOne, hx, mul_one]
      exact hres
    · exact fun h => by simp [h] at hx
    · rw [hshift, map_sub, _root_.sub_apply, hEx, sub_self]

/-- A uniform bound `K` for the old resolvent on `Γ` gives the stated resolvent
difference bound everywhere on `Γ` when `K * ‖E‖ < 1`. The same margin keeps
every point of `Γ` outside the perturbed spectrum. -/
theorem resolvent_perturbation_uniform (A E : Matrix ι ι ℂ) (Γ : Set ℂ) (K : ℝ)
    (hK : 0 ≤ K) (hΓ : ∀ z ∈ Γ, z ∉ spectrum ℂ A ∧ ‖resolvent A z‖ ≤ K)
    (hsmall : K * ‖E‖ < 1) :
    ∀ z ∈ Γ, z ∉ spectrum ℂ (A + E) ∧
      ‖resolvent (A + E) z - resolvent A z‖ ≤
        K ^ 2 * ‖E‖ / (1 - K * ‖E‖) := by
  intro z hz
  obtain ⟨hzA, hbound⟩ := hΓ z hz
  let S := algebraMap ℂ (Matrix ι ι ℂ) z - A
  let R := resolvent A z
  let R' := resolvent (A + E) z
  have hS : IsUnit S := spectrum.notMem_iff.mp hzA
  have hSR : S * R = 1 := Ring.mul_inverse_cancel _ hS
  have hRS : R * S = 1 := Ring.inverse_mul_cancel _ hS
  have hshift : algebraMap ℂ (Matrix ι ι ℂ) z - (A + E) = S - E := by simp [S, sub_sub]
  have hRE : ‖R * E‖ ≤ K * ‖E‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg E))
  have hS' : IsUnit (S - E) := by
    have hfactor : S - E = S * (1 - R * E) := by
      rw [mul_sub, mul_one, ← mul_assoc, hSR, one_mul]
    rw [hfactor]
    exact hS.mul (IsUnit.one_sub_of_norm_lt_one (hRE.trans_lt hsmall))
  refine ⟨spectrum.notMem_iff.mpr (by rw [hshift]; exact hS'), ?_⟩
  have hS'R' : (S - E) * R' = 1 := by
    have hinv : R' = (S - E)⁻¹ʳ := by simp [R', resolvent, hshift]
    rw [hinv, Ring.mul_inverse_cancel _ hS']
  have hdiff : R' - R = R * E * R' := by
    calc
      R' - R = (R * S) * R' - R * ((S - E) * R') := by rw [hRS, hS'R', one_mul, mul_one]
      _ = _ := by noncomm_ring
  have hnorm : ‖R' - R‖ ≤ K * ‖E‖ * ‖R'‖ := by
    rw [hdiff]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hRE (norm_nonneg _))
  have hR' : ‖R'‖ ≤ K / (1 - K * ‖E‖) := by
    have htriangle : ‖R'‖ ≤ ‖R' - R‖ + ‖R‖ := by
      simpa only [sub_add_cancel] using norm_add_le (R' - R) R
    apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
    linarith [add_le_add hnorm hbound]
  calc
    ‖R' - R‖ ≤ K * ‖E‖ * ‖R'‖ := hnorm
    _ ≤ K * ‖E‖ * (K / (1 - K * ‖E‖)) :=
      mul_le_mul_of_nonneg_left hR' (mul_nonneg hK (norm_nonneg E))
    _ = _ := by ring

end Qatlib.Papers.NonHermitian20.ResolventBound
