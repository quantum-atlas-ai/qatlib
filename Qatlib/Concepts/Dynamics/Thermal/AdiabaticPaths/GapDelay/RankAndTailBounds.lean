/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Thermal.AdiabaticPaths.GapDelay.InterpolationSpectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Low-rank and coordinate-tail perturbations

A subspace of low Rayleigh energy remains a trial space after intersection with the kernel of a
low-rank perturbation. Diagonal perturbations supported on a tail of the computational basis
contribute at most their maximum weight times the squared Euclidean mass in that tail.
The ground-gap estimate also uses a separate lower bound on the perturbed ground energy.
-/

namespace Qatlib.Concepts.AdiabaticPaths.GapDelay

open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Matrix Module
open scoped BigOperators Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The unnormalized real Rayleigh form on the complex Euclidean space. -/
noncomputable def rayleighEnergy (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) : ℝ :=
  (inner ℂ v (A.toEuclideanLin v)).re

/-- Rayleigh forms add under addition of Hamiltonians. -/
theorem rayleigh_energy_add (A B : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    rayleighEnergy (A + B) v = rayleighEnergy A v + rayleighEnergy B v := by
  simp only [rayleighEnergy, map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]

/-- The dimension of a subspace of trial vectors with energy at most `E` forces the ordered
eigenvalue at index `k` to be at most `E`, even after adding a rank-limited term and
a perturbation whose Rayleigh form is bounded on the trial space. -/
theorem energy_le_of_rank_and_trial {A R T : Matrix I I ℂ} (h : (A + R + T).IsHermitian)
    (k : Fin (Fintype.card I)) (S : Submodule ℂ (EuclideanSpace ℂ I))
    (hS : k.val + R.rank < finrank ℂ S) {E ε : ℝ}
    (hA : ∀ v ∈ S, rayleighEnergy A v ≤ E * ‖v‖ ^ 2)
    (hT : ∀ v ∈ S, rayleighEnergy T v ≤ ε * ‖v‖ ^ 2) :
    energy h k ≤ E + ε := by
  classical
  let K := LinearMap.ker R.toEuclideanLin
  let b := orderedHermitianBasis h
  let U := spectralSpan b (Finset.Iic k.rev)
  have hdimK : R.rank + finrank ℂ K = Fintype.card I := by
    have hr := R.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun I ℂ).toBasis
      (EuclideanSpace.basisFun I ℂ).toBasis
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at hr
    simpa only [K, hr, finrank_euclideanSpace] using
      R.toEuclideanLin.finrank_range_add_finrank_ker
  have hdimSK := Submodule.finrank_sup_add_finrank_inf_eq S K
  have hsupSK : finrank ℂ ↥(S ⊔ K) ≤ Fintype.card I := by
    simpa only [finrank_euclideanSpace] using Submodule.finrank_le (S ⊔ K)
  have hU : finrank ℂ U = Fintype.card I - k.val := by
    rw [spectralSpan_finrank, Fin.card_Iic, Fin.val_rev]
    have := k.isLt
    omega
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ K) U
  have hsup : finrank ℂ ↥((S ⊓ K) ⊔ U) ≤ Fintype.card I := by
    simpa only [finrank_euclideanSpace] using Submodule.finrank_le ((S ⊓ K) ⊔ U)
  have hn : S ⊓ K ⊓ U ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot, hU] at hdim
    have := k.isLt
    omega
  obtain ⟨v, hv, hv0⟩ := (S ⊓ K ⊓ U).ne_bot_iff.mp hn
  have hR : rayleighEnergy R v = 0 := by
    have hRv : R.toEuclideanLin v = 0 := LinearMap.mem_ker.mp hv.1.2
    simp [rayleighEnergy, hRv]
  have hlo : energy h k * ‖v‖ ^ 2 ≤ rayleighEnergy (A + R + T) v := by
    rw [rayleighEnergy, orderedHermitian_rayleigh h, spectral_norm_sq_basis b, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ≤ k.rev
    · exact mul_le_mul_of_nonneg_right (h.eigenvalues₀_antitone hj) (Complex.normSq_nonneg _)
    · rw [spectralSpan_repr_zero b _ hv.2 (by simpa using hj)]
      simp
  rw [rayleigh_energy_add, rayleigh_energy_add, hR, add_zero] at hlo
  apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0))).mp
  nlinarith [hA v hv.1.1, hT v hv.1.1]

/-- A rank-`r` Hermitian perturbation can raise an ordered eigenvalue by at most
`r` places in the original spectrum, provided the shifted index exists. -/
theorem energy_add_le_rank_shift {A R : Matrix I I ℂ} (hA : A.IsHermitian)
    (hR : R.IsHermitian) (k j : Fin (Fintype.card I)) (hj : k.val + R.rank ≤ j.val) :
    energy (hA.add hR) k ≤ energy hA j := by
  let b := orderedHermitianBasis hA
  let S := spectralSpan b (Finset.Ici j.rev)
  have hS : k.val + R.rank < finrank ℂ S := by
    rw [spectralSpan_finrank, Fin.card_Ici, Fin.val_rev]
    have := j.isLt
    omega
  have hlo (v : EuclideanSpace ℂ I) (hv : v ∈ S) :
      rayleighEnergy A v ≤ energy hA j * ‖v‖ ^ 2 := by
    rw [rayleighEnergy, orderedHermitian_rayleigh hA, spectral_norm_sq_basis b, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : j.rev ≤ l
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hl) (Complex.normSq_nonneg _)
    · rw [spectralSpan_repr_zero b _ hv (by simpa using hl)]
      simp
  have h := energy_le_of_rank_and_trial (R := R) (T := 0)
    (show (A + R + 0).IsHermitian by simpa using hA.add hR) k S hS hlo
    (ε := 0) (by simp [rayleighEnergy])
  simpa using h

/-- The diagonal potential with real coefficients `w` on the chosen coordinates and zero
outside them. The set may be the coordinates whose Hamming weights exceed a threshold. -/
def tailPotential (tail : Finset I) (w : I → ℝ) : Matrix I I ℂ :=
  diagonal (fun i => if i ∈ tail then (w i : ℂ) else 0)

omit [Fintype I] in
/-- The diagonal tail potential is Hermitian. -/
theorem tail_potential_hermitian (tail : Finset I) (w : I → ℝ) :
    (tailPotential tail w).IsHermitian := by
  apply isHermitian_diagonal_iff.mpr
  intro i
  by_cases hi : i ∈ tail <;> simp [hi, IsSelfAdjoint]

/-- The energy contribution of the tail potential is its weighted squared coordinate mass. -/
theorem rayleigh_energy_tail (tail : Finset I) (w : I → ℝ) (v : EuclideanSpace ℂ I) :
    rayleighEnergy (tailPotential tail w) v = ∑ i ∈ tail, w i * Complex.normSq (v i) := by
  rw [rayleighEnergy, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Complex.re_sum]
  have ht : Finset.univ.filter (· ∈ tail) = tail := by ext i; simp
  conv_rhs => rw [← ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change (((tailPotential tail w) *ᵥ WithLp.ofLp v) i * star (v i)).re = _
  rw [tailPotential, mulVec_diagonal]
  by_cases hi : i ∈ tail
  · simp only [hi, ite_true]
    rw [← Complex.ofReal_re (w i * Complex.normSq (v i)), Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self]
    congr 1
    change (w i : ℂ) * v i * star (v i) = (w i : ℂ) * (star (v i) * v i)
    ring
  · simp [hi]

/-- If the potential coefficients are at most `W` and the trial space has at most
`η` of its squared Euclidean mass in the tail, the gap is bounded by the trial energy
plus `W * η` minus the supplied ground-energy floor. The trial dimension pays for the
rank of the separate perturbation. -/
theorem ground_gap_le_of_rank_and_tail {A R : Matrix I I ℂ}
    (hA : A.IsHermitian) (hR : R.IsHermitian) (hd : 2 ≤ Fintype.card I)
    (tail : Finset I) (w : I → ℝ) (S : Submodule ℂ (EuclideanSpace ℂ I))
    (hS : 1 + R.rank < finrank ℂ S) {E L W η : ℝ} (hW : 0 ≤ W)
    (hw : ∀ i ∈ tail, w i ≤ W)
    (hAtrial : ∀ v ∈ S, rayleighEnergy A v ≤ E * ‖v‖ ^ 2)
    (hmass : ∀ v ∈ S, ∑ i ∈ tail, Complex.normSq (v i) ≤ η * ‖v‖ ^ 2)
    (hfloor : L ≤ energy ((hA.add hR).add (tail_potential_hermitian tail w)) ⟨0, by omega⟩) :
    groundGap ((hA.add hR).add (tail_potential_hermitian tail w)) hd ≤ E + W * η - L := by
  have hu := energy_le_of_rank_and_trial ((hA.add hR).add (tail_potential_hermitian tail w))
    ⟨1, by omega⟩ S hS hAtrial (ε := W * η) (by
      intro v hv
      rw [rayleigh_energy_tail]
      calc
        _ ≤ ∑ i ∈ tail, W * Complex.normSq (v i) := Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_right (hw i hi) (Complex.normSq_nonneg _))
        _ ≤ _ := by
          rw [← Finset.mul_sum, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hmass v hv) hW)
  dsimp [groundGap]
  linarith

end Qatlib.Concepts.AdiabaticPaths.GapDelay
