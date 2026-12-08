/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABoolSAT22.MainResults.Definitions.SourceDefinitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Growth of the complex log-partition function

For [QAOABoolSAT22], Lemma 23, the triangle inequality for the
exponential sum gives the coordinate-wise bound of equation (77).
Cauchy–Schwarz gives a uniform Euclidean growth bound. At a zero of the
partition sum, Lean's total logarithm has value zero. The normalization
of equation (47) ensures the bound still holds there.

[arXiv:2208.06909v1](https://arxiv.org/abs/2208.06909v1)
-/

namespace Qatlib.Papers.QAOABoolSAT22

open Qatlib.Papers.QAOABoolSAT22.MainResults
open scoped BigOperators

set_option autoImplicit false

/-- The exponential sum inside the logarithm in equation (76). -/
noncomputable def saddlePartition {A S : Type*} [Fintype A] [Fintype S]
    (q : ℕ) (Am : A → S → ℂ) (b : S → ℂ) (c z : A → ℂ) : ℂ :=
  ∑ s, b s * Complex.exp (∑ a, Am a s * qroot q (c a) * z a)

/-- The principal root has the real-power modulus used in equation (77). -/
private theorem norm_saddle_root (q : ℕ) (c : ℂ) :
    ‖qroot q c‖ = ‖c‖ ^ ((2 ^ q : ℝ)⁻¹) := by
  unfold qroot
  have h : (((2 ^ q : ℕ) : ℂ)⁻¹) = (((2 ^ q : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, Complex.norm_cpow_real, norm_neg]

/-- The powered partition sum satisfies the coordinate growth estimate at every
point, including zeros of the sum. The input `M` can be the row maxima. -/
theorem norm_partition_pow_le {A S : Type*} [Fintype A] [Fintype S]
    (q : ℕ) (Am : A → S → ℂ) (b : S → ℂ) (c : A → ℂ)
    (M : A → ℝ) (hM : ∀ a s, ‖Am a s‖ ≤ M a) (n : ℕ) (z : A → ℂ) :
    ‖saddlePartition q Am b c z ^ n‖ ≤ (∑ s, ‖b s‖) ^ n *
      Real.exp (n * ∑ a, M a * ‖c a‖ ^ ((2 ^ q : ℝ)⁻¹) * ‖z a‖) := by
  rw [norm_pow, Real.exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold saddlePartition
  calc
    _ ≤ ∑ s, ‖b s * Complex.exp (∑ a, Am a s * qroot q (c a) * z a)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ s, ‖b s‖ * Real.exp (∑ a, M a * ‖c a‖ ^ ((2 ^ q : ℝ)⁻¹) * ‖z a‖) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      calc
        _ ≤ ‖∑ a, Am a s * qroot q (c a) * z a‖ := Complex.re_le_norm _
        _ ≤ ∑ a, ‖Am a s * qroot q (c a) * z a‖ := norm_sum_le _ _
        _ ≤ _ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [norm_mul, norm_mul, norm_saddle_root]
          gcongr
          exact hM a s
    _ = _ := (Finset.sum_mul ..).symm

/-- Equation (77) for the normalized weights of equation (47). At a zero
of the partition sum, the right hand side is at least one. -/
theorem norm_exp_saddle_le {A S : Type*} [Fintype A] [Fintype S]
    (q : ℕ) (Am : A → S → ℂ) (b : S → ℂ) (hb : ∑ s, b s = 1) (c : A → ℂ)
    (M : A → ℝ) (hM : ∀ a s, ‖Am a s‖ ≤ M a) (n : ℕ) (z : A → ℂ) :
    ‖Complex.exp (n * Ffun q Am b c z)‖ ≤ (∑ s, ‖b s‖) ^ n *
      Real.exp (n * ∑ a, M a * ‖c a‖ ^ ((2 ^ q : ℝ)⁻¹) * ‖z a‖) := by
  change ‖Complex.exp ((n : ℂ) * Complex.log (saddlePartition q Am b c z))‖ ≤ _
  by_cases hz : saddlePartition q Am b c z = 0
  · rw [hz, Complex.log_zero, mul_zero, Complex.exp_zero, norm_one]
    have hS : (Finset.univ : Finset S).Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.mp h] at hb
    obtain ⟨s, _⟩ := hS
    have hmass : 1 ≤ ∑ s, ‖b s‖ := by
      simpa [hb] using norm_sum_le Finset.univ b
    have hn : 0 ≤ (n : ℝ) * ∑ a, M a * ‖c a‖ ^ ((2 ^ q : ℝ)⁻¹) * ‖z a‖ :=
      mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun a _ ↦ by
        have ha := (norm_nonneg (Am a s)).trans (hM a s)
        positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hmass) (Real.one_le_exp hn)
  · rw [Complex.exp_nat_mul, Complex.exp_log hz]
    exact norm_partition_pow_le q Am b c M hM n z

/-- For fixed coefficients and normalized weights, a single nonnegative growth
constant controls the saddle-point exponential for every sample size and every
Euclidean vector. -/
theorem exists_uniform_euclidean_saddle_bound {A S : Type*} [Fintype A] [Fintype S]
    (q : ℕ) (Am : A → S → ℂ) (b : S → ℂ) (hb : ∑ s, b s = 1) (c : A → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : EuclideanSpace ℂ A),
      ‖Complex.exp (n * Ffun q Am b c z)‖ ≤
        (∑ s, ‖b s‖) ^ n * Real.exp (n * C * ‖z‖) := by
  let M (a : A) := ∑ s, ‖Am a s‖
  let w (a : A) := M a * ‖c a‖ ^ ((2 ^ q : ℝ)⁻¹)
  refine ⟨Real.sqrt (∑ a, w a ^ 2), Real.sqrt_nonneg _, fun n z ↦ ?_⟩
  have hM (a : A) (s : S) : ‖Am a s‖ ≤ M a :=
    Finset.single_le_sum (fun t _ ↦ norm_nonneg (Am a t)) (Finset.mem_univ s)
  refine (norm_exp_saddle_le q Am b hb c M hM n z).trans ?_
  have hz_norm : Real.sqrt (∑ a, ‖z a‖ ^ 2) = ‖z‖ := (EuclideanSpace.norm_eq z).symm
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ w (fun a ↦ ‖z a‖)
  rw [hz_norm] at hcs
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg n)

end Qatlib.Papers.QAOABoolSAT22
