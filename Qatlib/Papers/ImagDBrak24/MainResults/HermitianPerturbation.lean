/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.HermitianMoments
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Perturbation of the pure-state double-bracket rotation

For the rank-one projector of a normalized vector, the operator norm of
the commutator in Lemma 8 of [GluzaEtAl2024ImagDBrak] equals the standard
deviation. This sharpens the coefficient of the perturbation bound.
Lemma 10 controls the Hilbert–Schmidt remainder for every real duration.
Both statements use the Hamiltonian in the caller's basis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

open Matrix
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : Matrix ι ι ℂ} {ψ : ι → ℂ}

private theorem pure_bracket_skew (hH : H.IsHermitian) (ψ : ι → ℂ) :
    (commutator H (pureState ψ))ᴴ = -commutator H (pureState ψ) := by
  have hp : (pureState ψ)ᴴ = pureState ψ := pureState_isHermitian ψ
  simp only [commutator, conjTranspose_sub, conjTranspose_mul, hH.eq, hp, neg_sub]

/-- The L² operator norm of the pure-state commutator equals the standard
deviation, even when the state is an eigenvector. -/
theorem pure_bracket_opNorm (hH : H.IsHermitian) (hψ : IsState ψ) :
    ‖commutator H (pureState ψ)‖ = Real.sqrt (matrixVariance H ψ) := by
  let K := commutator H (pureState ψ)
  have hk : Kᴴ = -K := pure_bracket_skew hH ψ
  have hv := matrixVariance_nonneg hH hψ
  have h₂ : ‖K * K‖ = ‖K‖^2 := by
    simpa only [hk, neg_mul, norm_neg, pow_two] using Matrix.l2_opNorm_conjTranspose_mul_self K
  have h₄ : ‖(K * K) * (K * K)‖ = ‖K * K‖^2 := by
    simpa only [Matrix.conjTranspose_mul, hk, neg_mul_neg, pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self (K * K)
  have hc : (K * K) * (K * K) = ((-matrixVariance H ψ : ℝ) : ℂ) • (K * K) := by
    have hcube : K^3 = ((-matrixVariance H ψ : ℝ) : ℂ) • K := pure_bracket_cube hH hψ
    rw [← Matrix.mul_assoc, ← pow_two, ← pow_succ, hcube, Matrix.smul_mul, pow_two]
  have hn : ‖K * K‖ = matrixVariance H ψ := by
    by_cases hz : K = 0
    · have ht : hsNormSq K = 2 * matrixVariance H ψ := lemma9_hermitian hH hψ
      simp [hz, hsNormSq] at ht
      simp [hz, ht]
    · rw [hc, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hv,
        pow_two] at h₄
      exact mul_right_cancel₀ (h₂.symm ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) h₄.symm
  rw [← hn, h₂, Real.sqrt_sq (norm_nonneg _)]

/-- Eq. (70) in the Euclidean operator norm, for any skew-Hermitian input. -/
theorem skew_exp_perturbation (K : Matrix ι ι ℂ) (hK : Kᴴ = -K) :
    ‖1 - NormedSpace.exp K‖ ≤ ‖K‖ := by
  have hA : (Complex.I • K).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hK]
    simp
  have h := norm_hermitian_exp_sub_le 0 (Complex.I • K) (by simp) hA
    (show (0:ℝ) ≤ 1 by norm_num)
  simpa [smul_smul, Complex.I_mul_I, norm_smul] using h

/-- Lemma 8 with the coefficient improved from two to one. -/
theorem lemma8_hermitian (hH : H.IsHermitian) (hψ : IsState ψ) :
    ‖1 - NormedSpace.exp (commutator H (pureState ψ))‖ ≤ Real.sqrt (matrixVariance H ψ) :=
  (skew_exp_perturbation _ (pure_bracket_skew hH ψ)).trans_eq (pure_bracket_opNorm hH hψ)

open scoped Matrix.Norms.Frobenius in
/-- Lemma 10 in an arbitrary basis. This is the Hilbert–Schmidt norm of
the actual signed matrix exponential remainder of Eq. (73). -/
theorem lemma10_hermitian (hH : H.IsHermitian) (hψ : IsState ψ) (r : ℝ) :
    let K := commutator H (pureState ψ)
    hsNorm (NormedSpace.exp (((-r : ℝ) : ℂ) • K) - 1 + (r : ℂ) • K) ≤
      r^2 * matrixVariance H ψ := by
  intro K
  have hk : Kᴴ = -K := pure_bracket_skew hH ψ
  have ha : (((-r : ℝ) : ℂ) • K)ᴴ = -(((-r : ℝ) : ℂ) • K) := by
    simp [Matrix.conjTranspose_smul, hk]
  have he : NormedSpace.exp (((-r : ℝ) : ℂ) • K) - 1 - ((-r : ℝ) : ℂ) • K =
      NormedSpace.exp (((-r : ℝ) : ℂ) • K) - 1 + (r : ℂ) • K := by simp
  have hb := skew_exp_remainder _ ha
  rw [he, ← hsNorm_eq_frobenius, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    mul_pow, sq_abs, ← hsNorm_eq_frobenius, show hsNorm K = Real.sqrt (hsNormSq K) from rfl,
    Real.sq_sqrt,
    show hsNormSq K = 2 * matrixVariance H ψ from lemma9_hermitian hH hψ] at hb
  · exact hb.trans_eq (by ring)
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end Qatlib.Papers.ImagDBrak24.MainResults
