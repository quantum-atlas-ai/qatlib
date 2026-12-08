/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground-state fidelity from the actual finite Hamiltonian

[GroundDBrak24], Eqs. (31) and (32), estimate ground-state fidelity from
the measured energy. The exact spectral probabilities come from the
orthonormal eigenbasis of a finite Hermitian Hamiltonian. A strict gap
above a specified ground eigenvector makes its Born probability at least
one half when the energy is at or below the midpoint.
-/

namespace Qatlib.Papers.GroundDBrak24.MainResults.SpectralFidelity

open scoped BigOperators ComplexConjugate InnerProductSpace
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The physical energy is the real part of the Hamiltonian expectation. -/
noncomputable def energy (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).re

/-- The probability for an eigenvector outcome in the orthonormal energy measurement. -/
noncomputable def born (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) (i : ι) : ℝ :=
  ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2

/-- A normalized state has total Born probability one in the energy basis. -/
theorem sum_born (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    ∑ i, born hH ψ i = 1 := by
  simpa [born, hψ] using hH.eigenvectorBasis.sum_sq_norm_inner_right ψ

/-- The Hamiltonian expectation is the probability-weighted mean of its actual eigenvalues. -/
theorem energy_eq_sum (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    energy H ψ = ∑ i, hH.eigenvalues i * born hH ψ i := by
  have eigen (i : ι) :
      H.toEuclideanLin (hH.eigenvectorBasis i) =
        (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
    apply PiLp.ext
    intro j
    have coordinate := congrFun (hH.mulVec_eigenvectorBasis i) j
    simpa [Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using coordinate
  have expand : H.toEuclideanLin ψ =
      ∑ i, ⟪hH.eigenvectorBasis i, ψ⟫_ℂ • H.toEuclideanLin (hH.eigenvectorBasis i) := by
    conv_lhs => rw [← hH.eigenvectorBasis.sum_repr' ψ]
    simp only [map_sum, map_smul]
  rw [energy, expand, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eigen, inner_smul_right, inner_smul_right]
  unfold born
  rw [← inner_conj_symm ψ (hH.eigenvectorBasis i), show
      ⟪hH.eigenvectorBasis i, ψ⟫_ℂ *
        ((hH.eigenvalues i : ℂ) * conj ⟪hH.eigenvectorBasis i, ψ⟫_ℂ) =
        (hH.eigenvalues i : ℂ) *
          (⟪hH.eigenvectorBasis i, ψ⟫_ℂ * conj ⟪hH.eigenvectorBasis i, ψ⟫_ℂ) by ring,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Subtracting the ground contribution gives the two-level lower bound on energy. -/
theorem ground_energy_le (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (g : ι) (E1 : ℝ) (hexcited : ∀ i ≠ g, E1 ≤ hH.eigenvalues i) :
    born hH ψ g * hH.eigenvalues g + (1 - born hH ψ g) * E1 ≤ energy H ψ := by
  have hmass := Finset.sum_erase_add Finset.univ (born hH ψ) (Finset.mem_univ g)
  rw [sum_born hH ψ hψ] at hmass
  have hrest : ∑ i ∈ Finset.univ.erase g, born hH ψ i = 1 - born hH ψ g := by
    linarith
  have hle : ∑ i ∈ Finset.univ.erase g, E1 * born hH ψ i ≤
      ∑ i ∈ Finset.univ.erase g, hH.eigenvalues i * born hH ψ i := by
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hexcited i (Finset.mem_erase.mp hi).1) (by unfold born; exact sq_nonneg _)
  rw [← Finset.mul_sum, hrest] at hle
  have htotal := Finset.sum_erase_add Finset.univ
    (fun i => hH.eigenvalues i * born hH ψ i) (Finset.mem_univ g)
  rw [← energy_eq_sum hH ψ] at htotal
  linarith only [hle, htotal]

/-- Eq. (31) is a lower bound on the squared overlap with the actual ground eigenvector. -/
theorem fidelity_lower (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (g : ι) (E1 : ℝ) (hgap : hH.eigenvalues g < E1)
    (hexcited : ∀ i ≠ g, E1 ≤ hH.eigenvalues i) :
    1 - (energy H ψ - hH.eigenvalues g) / (E1 - hH.eigenvalues g) ≤ born hH ψ g := by
  have h := ground_energy_le hH ψ hψ g E1 hexcited
  have hgap' := sub_pos.mpr hgap
  have hquot : 1 - born hH ψ g ≤
      (energy H ψ - hH.eigenvalues g) / (E1 - hH.eigenvalues g) := by
    apply (le_div_iff₀ hgap').2
    linarith only [h]
  linarith only [hquot]

/-- Eq. (32) gives a Born probability of at least one half from a mid-gap energy bound. -/
theorem fidelity_ge_half (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (g : ι) (E1 : ℝ) (hgap : hH.eigenvalues g < E1)
    (hexcited : ∀ i ≠ g, E1 ≤ hH.eigenvalues i)
    (hmid : energy H ψ ≤ (hH.eigenvalues g + E1) / 2) :
    1 / 2 ≤ born hH ψ g := by
  have hquot : (energy H ψ - hH.eigenvalues g) / (E1 - hH.eigenvalues g) ≤ 1 / 2 := by
    apply (div_le_iff₀ (sub_pos.mpr hgap)).2
    linarith only [hmid]
  linarith only [fidelity_lower hH ψ hψ g E1 hgap hexcited, hquot]

end Qatlib.Papers.GroundDBrak24.MainResults.SpectralFidelity
