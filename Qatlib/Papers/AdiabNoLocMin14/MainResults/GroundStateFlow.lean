/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.WalkSigns
public import Qatlib.Concepts.Discrete.Spectra.GraphSpectral.SpectralCheeger.ReversibleConductance

/-!
# Conductance of the ground-state walk

[JarretJordan2014], §4.2, Eqs. (26)–(38), uses the squared amplitudes of a positive
normalized eigenstate as a probability law. This construction connects the shifted
graph Hamiltonian to the variational Cheeger inequalities. The Dirichlet energy identity
keeps the factor of minus the eigenvalue in the similarity transform. Identifying the
variational infimum with the Hamiltonian's ordered excitation gap is a further spectral step.
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.AdiabNoLocMin14.MainResults

open Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Concepts.GraphSpectral.SpectralCheeger
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W ψ : V → ℝ} {E : ℝ}

/-- The stationary flow of the shifted Hamiltonian's positive normalized eigenstate. -/
def groundStateFlow (he : IsEigenstate G W ψ E) (hp : ∀ x, 0 < ψ x)
    (hE : E < 0) (hd : ∀ x, (G.degree x : ℝ) + W x ≤ 0) (hn : ∑ x, ψ x ^ 2 = 1) :
    ReversibleFlow V where
  mass x := ψ x ^ 2
  weight := walkFlux G W ψ E
  nonneg x y := by
    rw [← sq_mul_walkMatrix G hp hE.ne]
    exact mul_nonneg (sq_nonneg _) (walkNonneg G W ψ E hd hp hE x y)
  symm := walkFlux_detailed_balance G
  row_sum x := by
    simp_rw [fun y => walkFlux_detailed_balance G (W := W) (ψ := ψ) (E := E) x y]
    exact walkFlux_invariant G he hE.ne x
  total := hn

/-- Multiplying the chain's Dirichlet energy by minus E gives the shifted Hamiltonian
quadratic form on the test vector with coordinates ψ(x) f(x). -/
theorem ground_flow_energy (he : IsEigenstate G W ψ E) (hp : ∀ x, 0 < ψ x)
    (hE : E < 0) (hd : ∀ x, (G.degree x : ℝ) + W x ≤ 0) (hn : ∑ x, ψ x ^ 2 = 1)
    (f : V → ℝ) :
    -E * (groundStateFlow G he hp hE hd hn).energy f =
      (∑ x, ∑ y, (ψ x * f x) * hamiltonian G W x y * (ψ y * f y)) -
        E * ∑ x, (ψ x * f x)^2 := by
  rw [ReversibleFlow.energy_eq_second_moment_sub, mul_sub]
  simp only [groundStateFlow, walkFlux]
  have hsum : E * (∑ x, ∑ y, ψ x * hamiltonian G W x y * ψ y / E * (f x * f y)) =
      ∑ x, ∑ y, (ψ x * f x) * hamiltonian G W x y * (ψ y * f y) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    field_simp [hE.ne]
  simp_rw [mul_pow]
  linarith

/-- Every nontrivial such walk satisfies both Cheeger bounds with its actual edge flow
and the gap defined by its Rayleigh quotients. -/
theorem ground_flow_cheeger [Nontrivial V] (he : IsEigenstate G W ψ E) (hp : ∀ x, 0 < ψ x)
    (hE : E < 0) (hd : ∀ x, (G.degree x : ℝ) + W x ≤ 0) (hn : ∑ x, ψ x ^ 2 = 1) :
    let F := groundStateFlow G he hp hE hd hn
    ∃ h : F.cuts.Nonempty, F.conductance h ^ 2 / 2 ≤ F.gap ∧ F.gap ≤ 2 * F.conductance h := by
  let F := groundStateFlow G he hp hE hd hn
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have h := F.cuts_nonempty hxy (sq_pos_of_pos (hp x)) (sq_pos_of_pos (hp y))
  exact ⟨h, F.cheeger_lower h, F.cheeger_upper h⟩

end Qatlib.Papers.AdiabNoLocMin14.MainResults
