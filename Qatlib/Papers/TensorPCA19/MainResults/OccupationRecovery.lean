/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spike energy and one-particle recovery

In a real product basis aligned with the planted direction, the spike Hamiltonian is diagonal.
For an interaction on `k` particles its eigenvalue on a configuration of signal occupation `m`
is a scalar times `m.choose k`. In [Hastings2020TensorPCA], Eqs. (15) and (19), this scalar
is `λ k! N^k` for `k = p/2` in the even-order model and `λ² k! N^p` for `k = p-1` in
the odd-order model, with local dimension `N`.

We prove the deterministic variational and recovery steps of [Hastings2020TensorPCA],
Theorems 2–5, in this basis. The one-particle overlap is the signal probability averaged over
sites, which is the signal probability at any site for permutation-symmetric states.
The estimates take noise bounds as inputs. Construction of the Gaussian and cross-term
Hamiltonians, concentration and rounding are outside this model.

[arXiv:1907.12724v2](https://arxiv.org/abs/1907.12724v2)
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Qatlib.Papers.TensorPCA19.MainResults

open scoped BigOperators RealInnerProductSpace

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of sites in the signal basis state of a product configuration. -/
def signalOccupation (signal : ι) (x : Fin n → ι) : ℕ :=
  (Finset.univ.filter fun j => x j = signal).card

/-- The signal diagonal entry of the averaged one-particle density matrix, computed
from the Born weights of the configurations. -/
def oneParticleOverlap (signal : ι) (ψ : EuclideanSpace ℝ (Fin n → ι)) : ℝ :=
  (∑ x, ψ x ^ 2 * (signalOccupation signal x : ℝ)) / n

/-- The spike acting on real tensor-product amplitudes in the signal-aligned basis.
The diagonal value is `scale * m.choose k` for signal occupation `m`. -/
def spikeHamiltonian (signal : ι) (k : ℕ) (scale : ℝ) :
    EuclideanSpace ℝ (Fin n → ι) →L[ℝ] EuclideanSpace ℝ (Fin n → ι) :=
  Matrix.toEuclideanCLM (n := Fin n → ι) (𝕜 := ℝ) <|
    Matrix.diagonal fun x => scale * ((signalOccupation signal x).choose k : ℝ)

/-- The unit planted product vector with every site in the signal basis state. -/
def plantedState (signal : ι) : EuclideanSpace ℝ (Fin n → ι) :=
  PiLp.single 2 (fun _ => signal) 1

/-- Averaging the sitewise Born probabilities gives the expected fraction of signal sites. -/
theorem one_particle_overlap_eq_average (signal : ι)
    (ψ : EuclideanSpace ℝ (Fin n → ι)) :
    oneParticleOverlap signal ψ =
      (∑ j : Fin n, ∑ x : Fin n → ι, if x j = signal then ψ x ^ 2 else 0) / n := by
  unfold oneParticleOverlap
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [signalOccupation, Finset.natCast_card_filter, Finset.mul_sum, mul_ite, mul_one,
    mul_zero]

/-- The proportion of signal-only subsets of positive size is at most the proportion
of signal sites. This double count is the occupation estimate used in Theorems 3 and 5. -/
private theorem choose_mul_sites_le (m n k : ℕ) (hm : m ≤ n) (hk : 0 < k) :
    n * m.choose k ≤ m * n.choose k := by
  have hm' := Nat.choose_mul (n := m) (s := 1) (k := k) hk
  have hn' := Nat.choose_mul (n := n) (s := 1) (k := k) hk
  simp only [Nat.choose_one_right] at hm' hn'
  have hmono := Nat.choose_le_choose (k - 1) (Nat.sub_le_sub_right hm 1)
  refine Nat.le_of_mul_le_mul_right ?_ hk
  calc
    n * m.choose k * k = n * (m * (m - 1).choose (k - 1)) := by rw [Nat.mul_assoc, hm']
    _ ≤ n * (m * (n - 1).choose (k - 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)
    _ = m * n.choose k * k := by rw [Nat.mul_left_comm n m, ← hn', ← Nat.mul_assoc]

/-- The unit-state spike energy is the Born-weighted average of the occupation eigenvalues. -/
theorem spike_rayleigh_eq (signal : ι) (k : ℕ) (scale : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n → ι)) (hψ : ‖ψ‖ = 1) :
    (spikeHamiltonian signal k scale).rayleighQuotient ψ =
      ∑ x, ψ x ^ 2 * (scale * ((signalOccupation signal x).choose k : ℝ)) := by
  simp only [ContinuousLinearMap.rayleighQuotient, hψ, one_pow, div_one,
    ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  rw [real_inner_comm ψ, spikeHamiltonian, Matrix.inner_toEuclideanCLM]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.mulVec_diagonal]
  ring

/-- The planted product state attains the full spike energy used in the variational
detection arguments of Theorems 2 and 4. -/
theorem planted_spike_energy (signal : ι) (k : ℕ) (scale : ℝ) :
    (spikeHamiltonian (n := n) signal k scale).rayleighQuotient (plantedState signal) =
      scale * (n.choose k : ℝ) := by
  have hψ : ‖plantedState (n := n) signal‖ = 1 := by simp [plantedState]
  rw [spike_rayleigh_eq signal k scale _ hψ]
  classical
  rw [Finset.sum_eq_single (fun _ => signal)]
  · simp [plantedState, signalOccupation]
  · intro x _ hx
    simp [plantedState, hx]
  · simp

/-- On every unit state, the spike energy is bounded by the full planted energy
times the one-particle overlap. The bound holds uniformly at fixed interaction
size and scale and uses the actual binomial occupation spectrum. -/
theorem spike_energy_le_one_particle_overlap (signal : ι) {k : ℕ} (hk : 0 < k)
    {scale : ℝ} (hscale : 0 ≤ scale) (hn : 0 < n) :
    ∀ ψ : EuclideanSpace ℝ (Fin n → ι), ‖ψ‖ = 1 →
      (spikeHamiltonian signal k scale).rayleighQuotient ψ ≤
        (scale * (n.choose k : ℝ)) * oneParticleOverlap signal ψ := by
  intro ψ hψ
  rw [spike_rayleigh_eq signal k scale ψ hψ, oneParticleOverlap, ← mul_div_assoc]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ hn').mpr
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hm : signalOccupation signal x ≤ n := by
    simpa [signalOccupation] using Finset.card_filter_le Finset.univ (fun j : Fin n => x j = signal)
  have hc : (n : ℝ) * ((signalOccupation signal x).choose k : ℝ) ≤
      (signalOccupation signal x : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast choose_mul_sites_le _ _ _ hm hk
  calc
    ψ x ^ 2 * (scale * ((signalOccupation signal x).choose k : ℝ)) * (n : ℝ)
        = (ψ x ^ 2 * scale) * ((n : ℝ) * ((signalOccupation signal x).choose k : ℝ)) := by ring
    _ ≤ (ψ x ^ 2 * scale) * ((signalOccupation signal x : ℝ) * (n.choose k : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg _) hscale)
    _ = (scale * (n.choose k : ℝ)) * (ψ x ^ 2 * (signalOccupation signal x : ℝ)) := by ring

/-- A single spectral-norm budget controls the recovery bound for all unit states.
The perturbation may include both the noise and the odd-order cross terms. A
Rayleigh value at least `threshold` forces overlap at least
`(threshold - budget) / (scale * (n.choose k))`. -/
theorem one_particle_overlap_of_high_energy (signal : ι) {k : ℕ} (hk : 0 < k)
    (hkn : k ≤ n) {scale : ℝ} (hscale : 0 < scale)
    (error : EuclideanSpace ℝ (Fin n → ι) →L[ℝ] EuclideanSpace ℝ (Fin n → ι))
    {budget threshold : ℝ} (hbudget : ‖error‖ ≤ budget) :
    ∀ ψ : EuclideanSpace ℝ (Fin n → ι), ‖ψ‖ = 1 →
      threshold ≤ (spikeHamiltonian signal k scale + error).rayleighQuotient ψ →
      (threshold - budget) / (scale * (n.choose k : ℝ)) ≤ oneParticleOverlap signal ψ := by
  intro ψ hψ henergy
  have hchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have herror := ((le_abs_self _).trans (error.rayleighQuotient_le_norm ψ)).trans hbudget
  have hspike := spike_energy_le_one_particle_overlap signal hk hscale.le (hk.trans_le hkn) ψ hψ
  rw [ContinuousLinearMap.rayleighQuotient_add] at henergy
  rw [div_le_iff₀ (mul_pos hscale hchoose), mul_comm]
  linarith

/-- A threshold above the null spectral norm and below the perturbed planted
Rayleigh value separates the top Rayleigh values. For self-adjoint Hamiltonians
these are the largest eigenvalues, giving the deterministic detection step. -/
theorem spectral_detection_of_planted_energy (signal : ι) (k : ℕ) (scale : ℝ)
    (noise error : EuclideanSpace ℝ (Fin n → ι) →L[ℝ] EuclideanSpace ℝ (Fin n → ι))
    {threshold signalError : ℝ} (hnull : ‖noise‖ < threshold)
    (herr : -signalError ≤ error.rayleighQuotient (plantedState signal))
    (hsep : threshold ≤ scale * (n.choose k : ℝ) - signalError) :
    (⨆ ψ : {v : EuclideanSpace ℝ (Fin n → ι) // v ≠ 0}, noise.rayleighQuotient ψ) < threshold ∧
      threshold ≤ ⨆ ψ : {v : EuclideanSpace ℝ (Fin n → ι) // v ≠ 0},
        (spikeHamiltonian signal k scale + error).rayleighQuotient ψ := by
  have hp : plantedState (n := n) signal ≠ 0 := by
    intro h
    simpa [plantedState] using congrArg norm h
  let witness : {v : EuclideanSpace ℝ (Fin n → ι) // v ≠ 0} :=
    ⟨plantedState signal, hp⟩
  have : Nonempty {v : EuclideanSpace ℝ (Fin n → ι) // v ≠ 0} := ⟨witness⟩
  have upper (H : EuclideanSpace ℝ (Fin n → ι) →L[ℝ] EuclideanSpace ℝ (Fin n → ι)) :
      ∀ ψ : {v : EuclideanSpace ℝ (Fin n → ι) // v ≠ 0}, H.rayleighQuotient ψ ≤ ‖H‖ :=
    fun ψ => (le_abs_self _).trans (H.rayleighQuotient_le_norm ψ)
  refine ⟨(ciSup_le (upper noise)).trans_lt hnull, ?_⟩
  refine le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr (upper _)⟩ witness ?_
  change threshold ≤ (spikeHamiltonian signal k scale + error).rayleighQuotient (plantedState signal)
  rw [ContinuousLinearMap.rayleighQuotient_add, planted_spike_energy]
  linarith

end Qatlib.Papers.TensorPCA19.MainResults
