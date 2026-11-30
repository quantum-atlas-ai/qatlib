/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Symmetric kernel normalization and state preparation

For the continuous kernel factorization in
[LowSomma2025], Theorem 6, the product of the two
`L²` norms is minimized by the square-root factorization of the kernel modulus.
For a finite real state vector, a coordinatewise error controls the Euclidean
error after normalization as in Lemma 20. The results bound preparation
amplitudes and their normalization. Circuit synthesis remains open here.
See the [arXiv v2 preprint](https://arxiv.org/abs/2508.19238v2).
-/

open MeasureTheory

namespace Qatlib.Papers.LinNonunitary25.MainResults

/-- Every square-integrable factorization of the modulus of a complex kernel has
product of `L²` norms at least the kernel's `L¹` norm. -/
public theorem kernel_factorization_l1_le_l2_product
    (f : ℝ → ℂ) (l r : ℝ → ℝ) (hl : MemLp l 2) (hr : MemLp r 2)
    (hfactor : ∀ x, ‖l x‖ * ‖r x‖ = ‖f x‖) :
    (∫ x, ‖f x‖) ≤ Real.sqrt (∫ x, (l x) ^ 2) * Real.sqrt (∫ x, (r x) ^ 2) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := l) (g := r)
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
    (by simpa using hl) (by simpa using hr)
  simp_rw [hfactor] at h
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

/-- The symmetric square-root factors are square-integrable and attain the lower
bound in Theorem 6 for every integrable complex kernel. -/
public theorem symmetric_kernel_factorization_attains_l1
    (f : ℝ → ℂ) (hf : Integrable f) :
    let a := fun x => Real.sqrt ‖f x‖
    MemLp a 2 ∧ (∀ x, ‖a x‖ * ‖a x‖ = ‖f x‖) ∧
      Real.sqrt (∫ x, (a x) ^ 2) * Real.sqrt (∫ x, (a x) ^ 2) = ∫ x, ‖f x‖ := by
  dsimp only
  have he (x : ℝ) : (Real.sqrt ‖f x‖) ^ 2 = ‖f x‖ := Real.sq_sqrt (norm_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm)).2
    simpa only [he] using hf.norm
  · intro x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_two, he]
  · simp_rw [he]
    rw [← pow_two, Real.sq_sqrt (integral_nonneg fun _ => norm_nonneg _)]

/-- The coordinatewise approximation regime in Lemma 20 guarantees a nonzero
approximant. Its Euclidean error after normalization is at most `2 √M ε`,
which strengthens the stated constant `4`. -/
public theorem normalized_vector_error_le_of_coordinate_error
    (M : ℕ) (p f : EuclideanSpace ℝ (Fin M)) (ε : ℝ)
    (hε : 0 ≤ ε) (hsmall : Real.sqrt (M : ℝ) * ε ≤ 1 / 2) (hf : ‖f‖ = 1)
    (hcoord : ∀ j, |p j - f j| ≤ ε) :
    p ≠ 0 ∧ ‖‖p‖⁻¹ • p - f‖ ≤ 2 * Real.sqrt (M : ℝ) * ε := by
  have hdiff : ‖p - f‖ ≤ Real.sqrt (M : ℝ) * ε := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε)).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    calc
      _ ≤ ∑ _j : Fin M, ε ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := (sq_le_sq₀ (abs_nonneg _) hε).mpr (hcoord j)
        simpa only [PiLp.sub_apply, sq_abs] using h
      _ = _ := by simp
  have hp : p ≠ 0 := by
    intro hp
    rw [hp, zero_sub, norm_neg, hf] at hdiff
    linarith
  have hn := norm_pos_iff.mpr hp
  have hmove : ‖‖p‖⁻¹ • p - p‖ = |‖p‖ - 1| := by
    conv_lhs => enter [1, 2]; rw [← one_smul ℝ p]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      _ = |(‖p‖⁻¹ - 1) * ‖p‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg p)]
      _ = _ := by rw [sub_mul, inv_mul_cancel₀ hn.ne', one_mul, abs_sub_comm]
  refine ⟨hp, ?_⟩
  calc
    _ ≤ ‖‖p‖⁻¹ • p - p‖ + ‖p - f‖ := by
      simpa only [dist_eq_norm] using dist_triangle (‖p‖⁻¹ • p) p f
    _ ≤ ‖p - f‖ + ‖p - f‖ := by
      rw [hmove, ← hf]
      exact add_le_add (abs_norm_sub_norm_le p f) le_rfl
    _ ≤ _ := by linarith

end Qatlib.Papers.LinNonunitary25.MainResults
