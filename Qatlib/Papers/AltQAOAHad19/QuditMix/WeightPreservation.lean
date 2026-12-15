/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.CubeSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Hamming-weight preservation by encoded XY mixers

The exchange of two different bits is the computational-basis action of the
normalized XY term in [HadfieldEtAl2019], Appendix C.1, Equation (79). A weighted
sum covers the ring Hamiltonian of Section 4.1.1, Equation (6), with coefficient
two for each unnormalized term. The proof preserves all Hamming sectors, including
the one-hot sector, through the actual matrix exponential.

[Versioned source](https://arxiv.org/html/1709.03489v2)
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AltQAOAHad19.QuditMix

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Qatlib.Concepts.ProbabilityCore.DistributionAA
  (cubeHamming cubeSwap cube_hamming_swap cube_swap_as_permutation)

/-- The normalized XY term exchanges unequal bits and annihilates the equal-bit states. -/
def xyExchange {n : ℕ} (i j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun output input =>
    if input i ≠ input j ∧ output = cubeSwap input i j then 1 else 0

/-- The Boolean register encoding of one qudit basis label. -/
def oneHot {n : ℕ} (a : Fin n) : Fin n → Bool :=
  fun i => decide (i = a)

/-- Different one-hot labels give different register basis states. -/
theorem one_hot_injective {n : ℕ} : Function.Injective (oneHot (n := n)) := by
  intro a b h
  have ha := congrFun h a
  simpa [oneHot] using ha.symm

/-- A wire swap moves the occupied coordinate to the transposed label. -/
theorem cube_swap_one_hot {n : ℕ} (a i j : Fin n) :
    cubeSwap (oneHot a) i j = oneHot (Equiv.swap i j a) := by
  rw [cube_swap_as_permutation]
  funext k
  have h : Equiv.swap i j k = a ↔ k = Equiv.swap i j a := by
    constructor
    · intro he
      simpa using congrArg (Equiv.swap i j) he
    · intro he
      simp [he]
  simp [oneHot, h]

/-- On the encoded qudit basis, an XY term has exactly the two exchange entries
of Equation (79) on its two distinct labels. -/
theorem xy_exchange_one_hot {n : ℕ} (i j a b : Fin n) (hij : i ≠ j) :
    xyExchange i j (oneHot a) (oneHot b) =
      if (b = i ∧ a = j) ∨ (b = j ∧ a = i) then 1 else 0 := by
  simp only [xyExchange, cube_swap_one_hot, one_hot_injective.eq_iff]
  by_cases hi : b = i
  · subst b
    simp [oneHot, hij, Ne.symm hij]
  · by_cases hj : b = j
    · subst b
      simp [oneHot, hij, Ne.symm hij]
    · simp [oneHot, hi, hj, Ne.symm hi, Ne.symm hj]

/-- Weighted sum of normalized exchange terms indexed by the chosen pairs of wires. -/
def xyMixer {n : ℕ} (edges : Finset (Fin n × Fin n)) (weight : Fin n × Fin n → ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ e ∈ edges, weight e • xyExchange e.1 e.2

/-- No transition is allowed between basis states of different Hamming weight. -/
def PreservesHammingWeight {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∀ output input, cubeHamming output ≠ cubeHamming input → M output input = 0

/-- A single exchange preserves the Hamming weight since transposition permutes the bits. -/
theorem xy_exchange_preserves_weight {n : ℕ} (i j : Fin n) :
    PreservesHammingWeight (xyExchange i j) := by
  intro output input hweight
  have hswap : output ≠ cubeSwap input i j := by
    intro h
    apply hweight
    rw [h, cube_hamming_swap]
  simp [xyExchange, hswap]

/-- Weighted sums of exchange terms have no matrix entries across Hamming sectors. -/
theorem xy_mixer_preserves_weight {n : ℕ} (edges : Finset (Fin n × Fin n))
    (weight : Fin n × Fin n → ℂ) : PreservesHammingWeight (xyMixer edges weight) := by
  intro output input hweight
  simp only [xyMixer, Matrix.sum_apply, Matrix.smul_apply,
    xy_exchange_preserves_weight _ _ output input hweight, smul_zero, Finset.sum_const_zero]

/-- Diagonal operator with the integer Hamming weight as each basis eigenvalue. -/
def hammingDiagonal (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  diagonal fun input => (cubeHamming input : ℂ)

/-- Commuting with the Hamming-weight diagonal is equivalent to preserving its sectors. -/
theorem commute_hamming_diagonal_iff {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Commute M (hammingDiagonal n) ↔ PreservesHammingWeight M := by
  constructor
  · intro h output input hweight
    have he := congrFun (congrFun h.eq output) input
    rw [hammingDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
      mul_comm (cubeHamming output : ℂ)] at he
    by_contra hnonzero
    have hw : (cubeHamming input : ℂ) = (cubeHamming output : ℂ) :=
      mul_left_cancel₀ hnonzero he
    exact hweight (by exact_mod_cast hw.symm)
  · intro h
    show M * hammingDiagonal n = hammingDiagonal n * M
    ext output input
    rw [hammingDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hweight : cubeHamming output = cubeHamming input
    · rw [hweight, mul_comm]
    · rw [h output input hweight, zero_mul, mul_zero]

/-- The matrix exponential of a scaled weighted XY Hamiltonian still preserves each
Hamming-weight sector. The one-hot sector is the case of weight one. -/
theorem exp_xy_mixer_preserves_weight {n : ℕ} (edges : Finset (Fin n × Fin n))
    (weight : Fin n × Fin n → ℂ) (c : ℂ) :
    PreservesHammingWeight (NormedSpace.exp (c • xyMixer edges weight)) := by
  have hscaled : PreservesHammingWeight (c • xyMixer edges weight) := by
    intro output input h
    rw [Matrix.smul_apply, xy_mixer_preserves_weight edges weight output input h, smul_zero]
  exact (commute_hamming_diagonal_iff _).mp ((commute_hamming_diagonal_iff _).mpr hscaled).exp_left

end Qatlib.Papers.AltQAOAHad19.QuditMix
