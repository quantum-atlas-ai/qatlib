/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.SpectralFidelity
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ground-space weight from a spectral gap

Equations (31) and (32) of [GroundDBrak24] use the energy to certify
ground-state fidelity. In a degenerate ground space the invariant quantity
is the squared norm of the full orthogonal projection. Its spectral sum
includes every eigenvector at the ground energy.

The estimate in Eq. (41) can also be used with an independently certified
error radius. In that case the upper end of the energy interval must pass
the midpoint test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.GroundProjector

open Matrix
open scoped InnerProductSpace
open Qatlib.Papers.GroundDBrak24.MainResults.SpectralFidelity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The measurement probability of a whole energy eigenspace, for a unit input. -/
def weight (H : Matrix ι ι ℂ) (E : ℝ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  ‖(Module.End.eigenspace H.toEuclideanLin (E : ℂ)).starProjection ψ‖ ^ 2

private theorem eigenvector_mem (hH : H.IsHermitian) (i : ι) :
    hH.eigenvectorBasis i ∈
      Module.End.eigenspace H.toEuclideanLin (hH.eigenvalues i : ℂ) := by
  apply Module.End.mem_eigenspace_iff.mpr
  apply PiLp.ext
  intro j
  simpa [Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
    congrFun (hH.mulVec_eigenvectorBasis i) j

/-- Projection onto an energy level adds the Born probabilities of every
basis vector at that level, independently of its multiplicity. -/
theorem weight_eq_sum (hH : H.IsHermitian) (E : ℝ) (ψ : EuclideanSpace ℂ ι) :
    weight H E ψ = ∑ i, if hH.eigenvalues i = E then born hH ψ i else 0 := by
  let K := Module.End.eigenspace H.toEuclideanLin (E : ℂ)
  change ‖K.starProjection ψ‖ ^ 2 = _
  rw [← hH.eigenvectorBasis.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : hH.eigenvalues i = E
  · have hm : hH.eigenvectorBasis i ∈ K := by
      have h := eigenvector_mem hH i
      rwa [hi] at h
    rw [ite_eq_left hi, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hm]
    rfl
  · have hne : (hH.eigenvalues i : ℂ) ≠ (E : ℂ) := by exact_mod_cast hi
    have horth : ⟪hH.eigenvectorBasis i, K.starProjection ψ⟫_ℂ = 0 :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).orthogonalFamily_eigenspaces hne
        ⟨_, eigenvector_mem hH i⟩ ⟨_, K.starProjection_apply_mem ψ⟩
    rw [ite_eq_right hi, horth, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- When the ground level is simple, the full projection agrees with the
single-eigenvector probability. -/
theorem weight_eq_born_of_simple (hH : H.IsHermitian) (g : ι) (ψ : EuclideanSpace ℂ ι)
    (hsimple : ∀ i, hH.eigenvalues i = hH.eigenvalues g → i = g) :
    weight H (hH.eigenvalues g) ψ = born hH ψ g := by
  rw [weight_eq_sum hH, Finset.sum_eq_single g]
  · simp
  · intro i _ hi
    exact ite_eq_right (fun he => hi (hsimple i he))
  · simp

/-- Each spectral component outside the whole ground space has energy at
least `E₁`. Taking the Born average bounds the physical expectation. -/
theorem ground_space_energy_le (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (E₀ E₁ : ℝ)
    (hsep : ∀ i, hH.eigenvalues i ≠ E₀ → E₁ ≤ hH.eigenvalues i) :
    E₀ * weight H E₀ ψ + E₁ * (1 - weight H E₀ ψ) ≤ energy H ψ := by
  have h : (∑ i, (E₁ * born hH ψ i - (E₁ - E₀) *
      (if hH.eigenvalues i = E₀ then born hH ψ i else 0))) ≤
      ∑ i, hH.eigenvalues i * born hH ψ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : hH.eigenvalues i = E₀
    · rw [ite_eq_left hi, hi]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hi, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hsep i hi) (sq_nonneg _)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_born hH ψ hψ, ← weight_eq_sum hH, ← energy_eq_sum hH] at h
  linarith only [h]

/-- Equation (31) for the whole ground eigenspace. The index `g` names a
ground energy and places no restriction on the multiplicity of that value. -/
theorem fidelity_lower (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (g : ι) (E₁ : ℝ) (hgap : hH.eigenvalues g < E₁)
    (hsep : ∀ i, hH.eigenvalues i ≠ hH.eigenvalues g → E₁ ≤ hH.eigenvalues i) :
    1 - (energy H ψ - hH.eigenvalues g) / (E₁ - hH.eigenvalues g) ≤
      weight H (hH.eigenvalues g) ψ := by
  have h := ground_space_energy_le hH hψ _ E₁ hsep
  rw [sub_le_comm, le_div_iff₀ (sub_pos.mpr hgap)]
  linarith only [h]

/-- Equation (32) certifies at least one-half probability of observing the
ground energy, even with degeneracy. -/
theorem fidelity_ge_half (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (g : ι) (E₁ : ℝ) (hgap : hH.eigenvalues g < E₁)
    (hsep : ∀ i, hH.eigenvalues i ≠ hH.eigenvalues g → E₁ ≤ hH.eigenvalues i)
    (hmid : energy H ψ ≤ (hH.eigenvalues g + E₁) / 2) :
    1 / 2 ≤ weight H (hH.eigenvalues g) ψ := by
  have hq : (energy H ψ - hH.eigenvalues g) / (E₁ - hH.eigenvalues g) ≤ 1 / 2 := by
    apply (div_le_iff₀ (sub_pos.mpr hgap)).mpr
    linarith only [hmid]
  linarith only [hq, fidelity_lower hH hψ g E₁ hgap hsep]

/-- A deterministic error margin for the estimate in Eq. (41). A bound on
the energy error is required in addition to the observed midpoint test. -/
theorem estimated_energy_certificate (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (g : ι) (E₁ : ℝ) (hgap : hH.eigenvalues g < E₁)
    (hsep : ∀ i, hH.eigenvalues i ≠ hH.eigenvalues g → E₁ ≤ hH.eigenvalues i)
    {estimate radius : ℝ} (herr : |energy H ψ - estimate| ≤ radius) :
    1 - (estimate + radius - hH.eigenvalues g) / (E₁ - hH.eigenvalues g) ≤
        weight H (hH.eigenvalues g) ψ ∧
      (estimate + radius ≤ (hH.eigenvalues g + E₁) / 2 →
        1 / 2 ≤ weight H (hH.eigenvalues g) ψ) := by
  have hub : energy H ψ ≤ estimate + radius := by linarith only [(abs_le.mp herr).2]
  refine ⟨le_trans ?_ (fidelity_lower hH hψ g E₁ hgap hsep),
    fun hm => fidelity_ge_half hH hψ g E₁ hgap hsep (hub.trans hm)⟩
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (sub_le_sub_right hub _) (sub_nonneg.mpr hgap.le)) _


/-- In the Hamiltonian `diag(0,0,1)`, a normalized state can have ground-space
weight one yet zero overlap with a specified ground vector. Thus the midpoint
test alone cannot identify a particular vector in a degenerate ground space. -/
theorem fixed_vector_counterexample :
    let H : Matrix (Fin 3) (Fin 3) ℂ := diagonal (fun i => if i = 2 then 1 else 0)
    let x : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    H.IsHermitian ∧ spectrum ℂ H = {0, 1} ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      H.toEuclideanLin x = 0 ∧ H.toEuclideanLin y = 0 ∧ energy H y = 0 ∧
      weight H 0 y = 1 ∧ ‖⟪x, y⟫_ℂ‖ ^ 2 = 0 := by
  intro H x y
  have hH : H.IsHermitian := by
    apply isHermitian_diagonal_iff.mpr
    intro i
    by_cases hi : i = 2 <;> simp [hi, IsSelfAdjoint]
  have hs : spectrum ℂ H = {0, 1} := by
    rw [show H = diagonal (fun i : Fin 3 => if i = 2 then (1 : ℂ) else 0) from rfl,
      spectrum_diagonal]
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = 2 <;> simp [hi]
    · intro hz
      rcases Set.mem_insert_iff.mp hz with rfl | h
      · exact ⟨0, by simp⟩
      · rw [Set.mem_singleton_iff] at h
        exact ⟨2, by simp [h]⟩
  have hnorm (i : Fin 3) : ‖(EuclideanSpace.single i 1 : EuclideanSpace ℂ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have he (i : Fin 3) (hi : i ≠ 2) :
      H.toEuclideanLin (EuclideanSpace.single i 1) = 0 := by
    apply PiLp.ext
    intro j
    change (H *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp) j = 0
    by_cases hj : j = i
    · subst j
      simp [H, Matrix.mulVec_diagonal, hi]
    · simp [H, Matrix.mulVec_diagonal, EuclideanSpace.single, hj]
  have hy : H.toEuclideanLin y = 0 := he 1 (by decide)
  have hg : y ∈ Module.End.eigenspace H.toEuclideanLin ((0 : ℝ) : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, Complex.ofReal_zero, zero_smul, hy]
  refine ⟨hH, hs, hnorm 0, hnorm 1, he 0 (by decide), hy, ?_, ?_, ?_⟩
  · simp [energy, hy]
  · rw [weight, Submodule.starProjection_eq_self_iff.mpr hg, show ‖y‖ = 1 from hnorm 1, one_pow]
  · simp [x, y, EuclideanSpace.inner_single_left, EuclideanSpace.single]

end Qatlib.Papers.GroundDBrak24.MainResults.GroundProjector
