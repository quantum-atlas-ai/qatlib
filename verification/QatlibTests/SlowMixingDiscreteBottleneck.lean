/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SlowMixing24.MainResults.DiscreteBottleneck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discrete quantum bottleneck consumer

A two-qubit phase flip has Hamming range zero. The outer two basis states form
the two regions, with the other two states carrying a strictly positive stationary
bottleneck mass. The test applies the bounds at positive iteration counts.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators ComplexOrder ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.SlowMixing24.MainResults
open Qatlib.Papers.SlowMixing24.MainResults

namespace QatlibTests.SlowMixingDiscreteBottleneck

noncomputable section

/-- The coordinate projector onto the positions where the zero-one vector `v` equals one. -/
private def indicatorProjector (v : Fin 4 → ℕ) (hv : ∀ i, v i = 0 ∨ v i = 1) : Projector 2 where
  mat := diagonal fun i => (v i : ℂ)
  hermitian := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      rcases hv i with h | h <;> simp [h]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ hji]
  idempotent := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rcases hv i with h | h <;> simp [h]

private def va : Fin 4 → ℕ := ![1, 0, 0, 0]
private def vb : Fin 4 → ℕ := ![0, 1, 1, 0]
private def vc : Fin 4 → ℕ := ![0, 0, 0, 1]

private def A : Projector 2 := indicatorProjector va (by decide)
private def B : Projector 2 := indicatorProjector vb (by decide)
private def C : Projector 2 := indicatorProjector vc (by decide)

private def K : Op 2 := diagonal ![1, -1, 1, 1]
private def S : Op 2 := diagonal ![7 / 10, 1 / 10, 1 / 10, 7 / 10]
private def ρ : Op 2 := S * S
private def σ : Op 2 := (A.weight ρ)⁻¹ • (S * A.mat * S)
private def T : Chan 2 := (mulRightLinearMap (Fin 4) ℂ Kᴴ).comp (mulLeftLinearMap (Fin 4) ℂ K)

/-- The weight of a coordinate projector on a diagonal operator is the real part of the
diagonal sum weighted by the zero-one vector. -/
private theorem indicatorProjector_weight (v : Fin 4 → ℕ) (hv : ∀ i, v i = 0 ∨ v i = 1)
    (r : Fin 4 → ℂ) :
    (indicatorProjector v hv).weight (diagonal r) = (∑ i : Fin 4, (v i : ℂ) * r i).re := by
  unfold Projector.weight tr indicatorProjector
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rfl

/-- The numerical witness has disjoint wells of mass `49/100` and barrier of mass `1/50`. -/
private theorem masses : A.weight ρ = 49 / 100 ∧ B.weight ρ = 1 / 50 ∧ C.weight ρ = 49 / 100 := by
  have hρ : ρ = diagonal (![7 / 10, 1 / 10, 1 / 10, 7 / 10] * ![7 / 10, 1 / 10, 1 / 10, 7 / 10]) :=
    Matrix.diagonal_mul_diagonal _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold A
    rw [hρ, indicatorProjector_weight, Fin.sum_univ_four]
    norm_num [va]
  · unfold B
    rw [hρ, indicatorProjector_weight, Fin.sum_univ_four]
    norm_num [vb]
  · unfold C
    rw [hρ, indicatorProjector_weight, Fin.sum_univ_four]
    norm_num [vc]

/-- Diagonal square roots with real entries are Hermitian. -/
private theorem hermitianS : S.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.conjTranspose_apply, diagonal_apply]

/-- The initial density is supported on the first well, giving zero initial `C` mass. -/
private theorem initialC : C.weight σ = 0 := by
  have hAmat : A.mat = diagonal fun i => (va i : ℂ) := rfl
  have hσ : σ = diagonal ((A.weight ρ)⁻¹ •
      (![7 / 10, 1 / 10, 1 / 10, 7 / 10] * (fun i => (va i : ℂ)) *
        ![7 / 10, 1 / 10, 1 / 10, 7 / 10])) := by
    unfold σ S
    rw [hAmat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_smul]
    rfl
  unfold C
  rw [hσ, indicatorProjector_weight, Fin.sum_univ_four]
  norm_num [vc, va]

/-- The single Kraus operator is unitary by diagonal multiplication. -/
private theorem complete : Kᴴ * K = 1 := by
  have hK : Kᴴ = K := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [K, Matrix.conjTranspose_apply, diagonal_apply]
  rw [hK]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]

/-- The concrete phase flip preserves the nonuniform diagonal stationary density. -/
private theorem stationary : T ρ = ρ := by
  change K * (S * S) * Kᴴ = S * S
  have hK : Kᴴ = K := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [K, Matrix.conjTranspose_apply, diagonal_apply]
  rw [hK]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K, S, diagonal_mul_diagonal, diagonal_apply]

/-- The separated basis states have Hamming distance two, and the phase flip cannot join them. -/
private theorem blockZero : C.mat * K * A.mat = 0 := by
  apply hamming_separation_annihilates_kraus_block (r := 0)
  · intro z w h
    exact Matrix.diagonal_apply_ne _ h
  · intro z w h
    exact Matrix.diagonal_apply_ne _ h
  · intro z w hz hw
    have hz3 : z.val = 3 := by
      unfold Projector.compSupport at hz
      fin_cases z <;> norm_num [C, indicatorProjector, Matrix.diagonal_apply, vc] at hz
      rfl
    have hw0 : w.val = 0 := by
      unfold Projector.compSupport at hw
      fin_cases w <;> norm_num [A, indicatorProjector, Matrix.diagonal_apply, va] at hw
      rfl
    rw [show z = (3 : Fin (2 ^ 2)) from Fin.ext hz3,
      show w = (0 : Fin (2 ^ 2)) from Fin.ext hw0]
    decide
  · intro z w h
    have hzw : z ≠ w := by
      rintro rfl
      simp [hammingDistZ] at h
    exact Matrix.diagonal_apply_ne _ hzw

/-- The three coordinate projectors partition the basis. -/
private theorem complement : (1 : Op 2) - A.mat = B.mat + C.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, C, indicatorProjector, Matrix.diagonal_apply, Matrix.one_apply,
      va, vb, vc]

/-- The phase flip has an adjoint effect dominated by the complement of the first well. -/
private theorem effect : DualBelow T C.mat (B.mat + C.mat) := by
  rw [← complement]
  exact dual_below_complement_of_kraus_block_zero A C T (fun _ : Fin 1 => K)
    (fun X => by simp [T]) (by simpa using complete) (fun _ => blockZero)

/-- The sandwich construction produces the required normalized dominated state. -/
private theorem conditioned : IsDensityOperator σ ∧ (ρ - A.weight ρ • σ).PosSemidef :=
  conditioned_density_and_domination A S hermitianS (by
    change 0 < A.weight ρ
    rw [masses.1]
    norm_num)

/-- Conjugation acts positively on every positive semidefinite input. -/
private theorem phasePositive (X : Op 2) (hX : X.PosSemidef) : (T X).PosSemidef :=
  hX.mul_mul_conjTranspose_same K

/-- The complete Kraus operator preserves trace. -/
private theorem phasePreservesTrace (X : Op 2) : Matrix.trace (T X) = Matrix.trace X := by
  change Matrix.trace (K * X * Kᴴ) = Matrix.trace X
  rw [Matrix.trace_mul_cycle, complete, Matrix.one_mul]

/-- Two nonzero time steps leave the sampler farther than `1/5` in trace distance. -/
example : 1 / 5 < traceDistance (((T : Op 2 → Op 2)^[2]) σ) ρ := by
  show 1 / 5 < traceDistance (T (T σ)) ρ
  have h := trace_distance_lower_bound_of_bottleneck T T B C ρ σ (A.weight ρ) 0
    (by rw [masses.1]; norm_num) le_rfl conditioned.1 conditioned.2 phasePositive
    phasePreservesTrace stationary effect (by simp [finiteDiamondNorm_zero]) 2
  rw [masses.1, masses.2.1, masses.2.2, initialC] at h
  norm_num at h
  linarith

/-- A constant-scale family recovers a positive nonmixing window uniformly across labels. -/
example : ∃ threshold prefactor rate : ℝ, 0 < threshold ∧ 0 < prefactor ∧ 0 < rate ∧
    ∀ j ≥ 0, ∀ k : ℕ, (k : ℝ) < prefactor * Real.exp (rate * (1 : ℝ)) →
      threshold < traceDistance (((T : Op 2 → Op 2)^[k]) σ) ρ := by
  apply exponential_nonmixing_of_bottlenecks (fun _ => 2) (fun _ => T) (fun _ => T)
    (fun _ => B) (fun _ => C) (fun _ => ρ) (fun _ => σ) (fun _ => A.weight ρ)
    (fun _ => 0) (fun _ => 1) (49 / 100) (Real.log 16) 0 (by norm_num)
    (Real.log_pos (by norm_num))
  intro _ _
  refine ⟨by rw [masses.1]; norm_num, le_rfl, conditioned.1, conditioned.2, phasePositive,
    phasePreservesTrace, stationary, effect, by simp [finiteDiamondNorm_zero], ?_, ?_, ?_⟩
  · rw [masses.2.2]
  · rw [initialC]
    norm_num
  · rw [masses.1, masses.2.1, mul_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
    norm_num

#print axioms hamming_separation_annihilates_kraus_block
#print axioms dual_below_complement_of_kraus_block_zero
#print axioms conditioned_density_and_domination
#print axioms trace_distance_lower_bound_of_bottleneck
#print axioms exponential_nonmixing_of_bottlenecks

end

end QatlibTests.SlowMixingDiscreteBottleneck
