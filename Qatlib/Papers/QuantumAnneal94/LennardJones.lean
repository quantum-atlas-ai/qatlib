/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Qatlib.Concepts.Dynamics.StateDynamics.ImaginaryFlow.DiffusionAnneal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Imaginary-time annealing and the Lennard–Jones potential

[FinnilaEtAl1994], Equations (1)–(5) of the
[arXiv v2 source](https://arxiv.org/src/chem-ph/9404003v2).
The diffusion equation and spectral gap bound describe the fixed-mass dynamics.
The reduced cluster Hamiltonian uses a supplied system of reduced pair distances.
Figures 2–4 and Table I in the source describe numerical outcomes.
The module establishes local and spectral estimates without a simulation
of the walker population or a guarantee of optimization by mass annealing.
-/

@[expose] public section

namespace Qatlib.Papers.QuantumAnneal94.LennardJones

open Qatlib.Concepts.ImaginaryFlow.DiffusionAnneal

noncomputable section

/-- Equation (3) gives the pair potential at a dimensionless separation. -/
def reducedPairPotential (ξ : ℝ) : ℝ :=
  4 * (ξ ^ (-12 : ℤ) - ξ ^ (-6 : ℤ))

/-- The physical pair potential uses energy scale `ε` and length scale `σ`. -/
def pairPotential (ε σ distance : ℝ) : ℝ :=
  ε * reducedPairPotential (distance / σ)

/-- Completing the square exposes the reduced pair-energy lower bound. -/
theorem reducedPairPotential_square (ξ : ℝ) :
    reducedPairPotential ξ = 4 * (ξ ^ (-6 : ℤ) - 1 / 2) ^ 2 - 1 := by
  have hp : ξ ^ (-12 : ℤ) = (ξ ^ (-6 : ℤ)) ^ (2 : ℕ) := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_num
  unfold reducedPairPotential
  rw [hp]
  ring

/-- The minimum possible reduced energy of one noncolliding pair is bounded below by `-1`. -/
theorem neg_one_le_reducedPairPotential (ξ : ℝ) : -1 ≤ reducedPairPotential ξ := by
  rw [reducedPairPotential_square]
  have h := sq_nonneg (ξ ^ (-6 : ℤ) - 1 / 2)
  linarith only [h]

/-- A pair attains the reduced lower bound exactly at inverse sixth power one half. -/
theorem reducedPairPotential_eq_neg_one_iff (ξ : ℝ) :
    reducedPairPotential ξ = -1 ↔ ξ ^ (-6 : ℤ) = 1 / 2 := by
  rw [reducedPairPotential_square]
  constructor
  · intro h
    have hs : (ξ ^ (-6 : ℤ) - 1 / 2) ^ 2 = 0 := by linarith only [h]
    apply sub_eq_zero.mp
    by_contra hn
    exact (pow_ne_zero 2 hn) hs
  · intro h
    simp [h]

/-- The ordered indices used to count each unordered pair once in Equation (4). -/
def pairIndices (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The reduced potential energy of a cluster with the supplied reduced separations. -/
def clusterPotential {N : ℕ} (ξ : Fin N → Fin N → ℝ) : ℝ :=
  ∑ p ∈ pairIndices N, reducedPairPotential (ξ p.1 p.2)

/-- The sum over pairs is bounded below by the sum of the individual lower bounds. -/
theorem clusterPotential_lower_bound {N : ℕ} (ξ : Fin N → Fin N → ℝ) :
    -(↑(pairIndices N).card : ℝ) ≤ clusterPotential ξ := by
  calc
    _ = ∑ _p ∈ pairIndices N, (-1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun p _ => neg_one_le_reducedPairPotential (ξ p.1 p.2)

/-- Equation (5) gives the dimensionless quantum parameter. -/
def quantumScale (hbar σ mass ε : ℝ) : ℝ :=
  hbar / (σ * Real.sqrt (mass * ε))

/-- The kinetic coefficient in Equation (4) is the physical coefficient
divided by the energy scale and the squared length scale. -/
theorem quantumScale_sq_half (hbar : ℝ) {σ mass ε : ℝ}
    (hσ : 0 < σ) (hm : 0 < mass) (hε : 0 < ε) :
    quantumScale hbar σ mass ε ^ 2 / 2 =
      diffusionCoefficient hbar mass / (σ ^ 2 * ε) := by
  unfold quantumScale diffusionCoefficient
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hm.le hε.le)]
  field_simp

/-- Equation (4) as a differential expression on the Cartesian coordinates of
`N` three-dimensional particles. The separations are in units of `σ`. -/
def reducedClusterAction {N : ℕ} (η : ℝ)
    (ξ : (Fin (3 * N) → ℝ) → Fin N → Fin N → ℝ)
    (ψ : (Fin (3 * N) → ℝ) → ℝ) (x : Fin (3 * N) → ℝ) : ℝ :=
  hamiltonianAction (η ^ 2 / 2) (fun u => clusterPotential (ξ u)) ψ x

end

end Qatlib.Papers.QuantumAnneal94.LennardJones
