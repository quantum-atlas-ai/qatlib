/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.FiniteSecondPerturbation

@[expose] public section

/-!
# Ground-vector overlap for a penalized finite-dimensional subspace

The energy estimates of [AharonovEtAl2007Adiabatic], Lemma 3.17
(printed pp. 18–19), bound the squared overlap of a restricted ground
vector with a physical ground vector.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Expanding in the eigenbasis bounds the Rayleigh value by the weight on the bottom eigenvector. -/
private theorem eigen_rayleigh_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Hamiltonian ι) (hι : 2 ≤ Fintype.card ι) (u : Vector ι) (hu : IsNormalized u) :
    ∃ χ : Vector ι, IsGroundVector H χ ∧
      let β := Complex.normSq (innerVec u χ)
      0 ≤ β ∧ β ≤ 1 ∧
      groundEnergy H (by omega) * β + secondLowestEnergy H hι * (1 - β) ≤ rayleigh H.mat u := by
  let j : ι := (eigIdx ι).symm ⟨Fintype.card ι - 1, by omega⟩
  let χ := eigVec H.mat H.herm j
  let a := groundEnergy H (by omega)
  let b := secondLowestEnergy H hι
  let w : ι → ℝ := fun k => Complex.normSq ((star (eigVec H.mat H.herm k)) ⬝ᵥ u)
  let β := w j
  have he : H.herm.eigenvalues j = a := by
    rw [eigenvalues_eq_eigenvalues₀]
    simp [a, j, groundEnergy, eigvals]
  have hχ : IsGroundVector H χ := by
    refine ⟨normSq_eigVec H.mat H.herm j, ?_⟩
    intro v hv
    rw [show rayleigh H.mat χ = H.herm.eigenvalues j from rayleigh_eigVec H.mat H.herm j, he]
    exact groundEnergy_le_rayleigh H (by omega) v hv
  have hβ : Complex.normSq (innerVec u χ) = β := by
    change Complex.normSq ((star u) ⬝ᵥ eigVec H.mat H.herm j) = w j
    rw [dot_star_eigVec H.mat H.herm u j]
    simp [w]
  have hsum : ∑ k, w k = 1 := by
    change ∑ k, Complex.normSq ((star (eigVec H.mat H.herm k)) ⬝ᵥ u) = 1
    rw [parseval_eigVec H.mat H.herm]
    exact hu
  have hrest : ∑ k ∈ Finset.univ.erase j, w k = 1 - β := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hsum
    change (∑ k ∈ Finset.univ.erase j, w k) + β = 1 at hsum
    linarith
  have hβ₀ : 0 ≤ β := Complex.normSq_nonneg _
  have hβ₁ : β ≤ 1 := by
    have hn : 0 ≤ ∑ k ∈ Finset.univ.erase j, w k :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  refine ⟨χ, hχ, ?_⟩
  simp only [hβ]
  refine ⟨hβ₀, hβ₁, ?_⟩
  change a * β + b * (1 - β) ≤ ((star u) ⬝ᵥ (H.mat *ᵥ u)).re
  rw [rayleigh_spectral H.mat H.herm]
  change a * β + b * (1 - β) ≤ ∑ k, H.herm.eigenvalues k * w k
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), he, ← hrest, Finset.mul_sum]
  rw [add_comm (a * β)]
  refine add_le_add ?_ (by rfl)
  apply Finset.sum_le_sum
  intro k hk
  have hk' : eigIdx ι k ≠ ⟨Fintype.card ι - 1, by omega⟩ := by
    intro hh
    exact (Finset.ne_of_mem_erase hk) ((eigIdx ι).injective (by simpa [j] using hh))
  exact mul_le_mul_of_nonneg_right (secondLowestEnergy_le_eigenvalues H hι k hk')
    (Complex.normSq_nonneg _)

/-- Lemma 3.17's squared overlap lower bound for a physical ground vector. -/
theorem perturbation_ground_overlap {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (V : Matrix ι σ ℂ) (hV : Vᴴ * V = 1) (A B : Hamiltonian ι) (J K : ℝ)
    (hJ : 2 * K < J) (hK : 0 ≤ K) (hσ : 2 ≤ Fintype.card σ) (hι : 2 ≤ Fintype.card ι)
    (hvan : ∀ a : Vector σ, B.mat *ᵥ (V *ᵥ a) = 0)
    (hpos : ∀ ψ : Vector ι, IsNormalized ψ → Vᴴ *ᵥ ψ = 0 → J ≤ rayleigh B.mat ψ)
    (hcross : ∀ x y : Vector ι, |((star x) ⬝ᵥ (A.mat *ᵥ y)).re| ≤
      K * Real.sqrt (normSq x) * Real.sqrt (normSq y))
    (ξ : Vector σ) (hξ : IsGroundVector (restrict V A hV) ξ)
    (hgap : 0 < spectralGap (restrict V A hV) hσ) :
    ∃ χ : Vector ι, IsGroundVector (A.add B) χ ∧
      1 - K ^ 2 / (spectralGap (restrict V A hV) hσ * (J - 2 * K)) ≤
        Complex.normSq (innerVec (V *ᵥ ξ) χ) := by
  let S := restrict V A hV
  let H := A.add B
  let a := groundEnergy S (by omega)
  let b := secondLowestEnergy S hσ
  let η := K ^ 2 / (J - 2 * K)
  let u := V *ᵥ ξ
  have hu : IsNormalized u := by
    change normSq (V *ᵥ ξ) = 1
    rw [normSq_isometry V hV]
    exact hξ.1
  obtain ⟨χ, hχ, hβ₀, hβ₁, hRay⟩ := eigen_rayleigh_weight H hι u hu
  let β := Complex.normSq (innerVec u χ)
  change 0 ≤ β at hβ₀
  change β ≤ 1 at hβ₁
  change groundEnergy H (by omega) * β + secondLowestEnergy H hι * (1 - β) ≤ rayleigh H.mat u at hRay
  have hA : a - η ≤ groundEnergy H (by omega) :=
    lemma_3_17_ground_lower V hV A B J K hJ hK (by omega) (by omega) hvan hpos hcross
  have hB : b - η ≤ secondLowestEnergy H hι :=
    perturbation_second_lower V hV A B J K hJ hK hσ hι hvan hpos hcross
  have hEq : rayleigh H.mat u = a := by
    change rayleigh (A.mat + B.mat) (V *ᵥ ξ) = a
    rw [rayleigh_add, ← rayleigh_isometry V hV A ξ, rayleigh_of_groundVector S (by omega) ξ hξ]
    have hb : rayleigh B.mat (V *ᵥ ξ) = 0 := by simp [rayleigh, hvan ξ]
    rw [hb, add_zero]
  rw [hEq] at hRay
  have hWeighted := add_le_add (mul_le_mul_of_nonneg_right hA hβ₀)
    (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hβ₁))
  change 0 < b - a at hgap
  have hErr : (1 - β) * (b - a) ≤ η := by
    have h := hWeighted.trans hRay
    nlinarith only [h]
  have hf : 1 - β ≤ η / (b - a) := (le_div_iff₀ hgap).2 hErr
  have hden : η / (b - a) = K ^ 2 / ((b - a) * (J - 2 * K)) := by
    dsimp only [η]
    rw [div_div, mul_comm (J - 2 * K)]
  rw [hden] at hf
  refine ⟨χ, hχ, ?_⟩
  change 1 - K ^ 2 / ((b - a) * (J - 2 * K)) ≤ β
  linarith only [hf]

end Qatlib.Papers.AdiabEquiv04.MainResults
