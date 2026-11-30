/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral error bounds for classical matrix-function estimation

For finite complex matrices we use the operator norm induced by Euclidean space.
The power cutoff is uniform over all contractions with a fixed norm bound.
For Hermitian matrices, the real continuous functional calculus transfers scalar
polynomial error to entries and to unnormalized local measurements.
The inversion bound uses the geometric polynomial from [CifuentesEtAl2024], Lemma 13,
as used in Theorem 38. The power cutoff and error transfer are the analytic steps
of Theorems 25 and 45. Oracle access, sampling and runtime bounds remain open here.

[arXiv v2](https://arxiv.org/abs/2410.13937v2)
-/

set_option autoImplicit false

open IsometricContinuousFunctionalCalculus Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.MatrixFunc24.MainResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each computational-basis entry is bounded by the Euclidean operator norm,
by applying the matrix to the corresponding unit basis vector. -/
private theorem norm_entry_le (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hi : ((EuclideanSpace.equiv ι ℂ).symm (A *ᵥ e)).ofLp i = A i j := by
    simp [e]
  calc
    ‖A i j‖ ≤ ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ e)‖ := by
      simpa only [hi] using
        PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm (A *ᵥ e)) i
    _ ≤ ‖A‖ := by simpa only [he, mul_one] using A.l2_opNorm_mulVec e

/-- A single cutoff for the given norm bound and precision bounds every later power
entry and every entry of the power-sandwiched contraction by the precision.
The diagonal sandwich entries give the unnormalized local readout for Hermitian powers. -/
theorem uniform_power_readout_cutoff (r ε : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A P : Matrix ι ι ℂ),
      ‖A‖ ≤ r → ‖P‖ ≤ 1 → ∀ (m : ℕ), k ≤ m → ∀ i j : ι,
        ‖(A ^ m) i j‖ ≤ ε ∧ ‖(A ^ m * P * A ^ m) i j‖ ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr₁
  refine ⟨k + 1, ?_⟩
  intro ι _ _ A P hA hP m hm i j
  have hmε : r ^ m ≤ ε := (pow_le_pow_of_le_one hr hr₁.le ((Nat.le_succ k).trans hm)).trans hk.le
  have hpow : ‖A ^ m‖ ≤ r ^ m :=
    (norm_pow_le' A ((Nat.zero_lt_succ k).trans_le hm)).trans
      (pow_le_pow_left₀ (norm_nonneg A) hA m)
  have hpow₁ : ‖A ^ m‖ ≤ 1 := hpow.trans (pow_le_one₀ hr hr₁.le)
  refine ⟨(norm_entry_le _ i j).trans (hpow.trans hmε), (norm_entry_le _ i j).trans ?_⟩
  calc
    ‖A ^ m * P * A ^ m‖ ≤ ‖A ^ m * P‖ * ‖A ^ m‖ := norm_mul_le _ _
    _ ≤ (‖A ^ m‖ * 1) * 1 :=
      mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hP (norm_nonneg _))) hpow₁ (norm_nonneg _) (by positivity)
    _ ≤ ε := by simpa only [mul_one] using hpow.trans hmε

/-- The finite geometric polynomial for reciprocal approximation, written without division
by the variable. On nonzero inputs it equals `(1 - (1 - x²)^m) / x`. -/
noncomputable def inverseGeometricPolynomial (m : ℕ) : ℝ[X] :=
  X * ∑ k ∈ Finset.range m, (1 - X ^ 2) ^ k

/-- Geometric reciprocal approximation in the Euclidean operator norm. The absolute
spectral gap covers both positive and negative eigenvalues. The reciprocal is evaluated
by the real continuous functional calculus on the spectrum. -/
theorem norm_inverse_geometric_error (A : Matrix ι ι ℂ) (hA : IsSelfAdjoint A)
    (hA₁ : ‖A‖ ≤ 1) (gap : ℝ) (hgap : 0 < gap) (hgap₁ : gap ≤ 1)
    (hspec : ∀ x ∈ spectrum ℝ A, gap ≤ |x|) (m : ℕ) :
    ‖cfc (fun x : ℝ => x⁻¹) A - aeval A (inverseGeometricPolynomial m)‖ ≤
      gap⁻¹ * (1 - gap ^ 2) ^ m := by
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ A) :=
    continuousOn_id.inv₀ fun x hx => abs_pos.mp (hgap.trans_le (hspec x hx))
  have hgapSq : 0 ≤ 1 - gap ^ 2 := sub_nonneg.mpr (pow_le_one₀ hgap.le hgap₁)
  rw [← cfc_polynomial (inverseGeometricPolynomial m) A hA,
    ← cfc_sub _ _ A hcont (inverseGeometricPolynomial m).continuousOn]
  refine norm_cfc_le (by positivity) fun x hx => ?_
  have hxgap := hspec x hx
  have hx₁ : |x| ≤ 1 := (by simpa only [Real.norm_eq_abs] using norm_spectrum_le A hx hA :
    |x| ≤ ‖A‖).trans hA₁
  have hx0 : x ≠ 0 := abs_pos.mp (hgap.trans_le hxgap)
  have hsq : gap ^ 2 ≤ x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hgap.le hxgap 2
  have hxpos : 0 ≤ 1 - x ^ 2 := by
    have hx₂ := pow_le_pow_left₀ (abs_nonneg x) hx₁ 2
    rw [sq_abs, one_pow] at hx₂
    exact sub_nonneg.mpr hx₂
  have hgeom : x * (x * ∑ k ∈ Finset.range m, (1 - x ^ 2) ^ k) = 1 - (1 - x ^ 2) ^ m := by
    linear_combination geom_sum_mul_neg (1 - x ^ 2) m
  have herr : x⁻¹ - x * ∑ k ∈ Finset.range m, (1 - x ^ 2) ^ k =
      x⁻¹ * (1 - x ^ 2) ^ m := by
    calc
      _ = x⁻¹ * (1 - x * (x * ∑ k ∈ Finset.range m, (1 - x ^ 2) ^ k)) := by
        field_simp
      _ = _ := by rw [hgeom, sub_sub_cancel]
  simp only [inverseGeometricPolynomial, eval_mul, eval_X, eval_finsetSum, eval_pow, eval_sub,
    eval_one, herr, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxpos _)]
  exact mul_le_mul (inv_anti₀ hgap hxgap) (pow_le_pow_left₀ hxpos (by linarith) m)
    (pow_nonneg hxpos _) (by positivity)

/-- At a fixed positive spectral gap and precision, one geometric polynomial works
uniformly for every finite Hermitian contraction with that gap. -/
theorem uniform_inverse_polynomial (gap ε : ℝ) (hgap : 0 < gap) (hgap₁ : gap ≤ 1)
    (hε : 0 < ε) :
    ∃ m : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ),
      IsSelfAdjoint A → ‖A‖ ≤ 1 → (∀ x ∈ spectrum ℝ A, gap ≤ |x|) →
      ‖cfc (fun x : ℝ => x⁻¹) A - aeval A (inverseGeometricPolynomial m)‖ ≤ ε := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (mul_pos hgap hε)
    (sub_lt_self 1 (pow_pos hgap 2))
  refine ⟨m, ?_⟩
  intro ι _ _ A hA hA₁ hspec
  refine (norm_inverse_geometric_error A hA hA₁ gap hgap hgap₁ hspec m).trans ?_
  calc
    _ ≤ gap⁻¹ * (gap * ε) := mul_le_mul_of_nonneg_left hm.le (by positivity)
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hgap.ne', one_mul]

/-- Uniform scalar approximation on the unit interval bounds every matrix entry
by the same error. For the unnormalized measurement with a contraction in the middle,
the entry error is at most `ε * (2 * bound + ε)`, where `bound` bounds the target function. -/
theorem polynomial_readout_error (A P : Matrix ι ι ℂ) (hA : IsSelfAdjoint A)
    (hA₁ : ‖A‖ ≤ 1) (hP : ‖P‖ ≤ 1) (f : ℝ → ℝ) (hf : Continuous f) (p : ℝ[X])
    (bound ε : ℝ) (hb : 0 ≤ bound) (hε : 0 ≤ ε)
    (hfbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖f x‖ ≤ bound)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖f x - p.eval x‖ ≤ ε)
    (i j : ι) :
    ‖(cfc f A - aeval A p) i j‖ ≤ ε ∧
    ‖(cfc f A * P * cfc f A - aeval A p * P * aeval A p) i j‖ ≤ ε * (2 * bound + ε) := by
  have hinterval : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    exact abs_le.mp ((norm_spectrum_le A hx hA).trans hA₁)
  set F := cfc f A
  set G := aeval A p
  have hF : ‖F‖ ≤ bound := norm_cfc_le hb fun x hx => hfbound x (hinterval hx)
  have hFG : ‖F - G‖ ≤ ε := by
    dsimp only [F, G]
    rw [← cfc_polynomial p A hA, ← cfc_sub _ _ A hf.continuousOn p.continuousOn]
    exact norm_cfc_le hε fun x hx => happrox x (hinterval hx)
  have hG : ‖G‖ ≤ bound + ε := by
    calc
      ‖G‖ = ‖F - (F - G)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖F‖ + ‖F - G‖ := norm_sub_le _ _
      _ ≤ bound + ε := add_le_add hF hFG
  have hsplit : F * P * F - G * P * G = (F - G) * P * F + G * P * (F - G) := by
    simp only [sub_mul, mul_sub]
    abel
  refine ⟨(norm_entry_le _ i j).trans hFG, (norm_entry_le _ i j).trans ?_⟩
  rw [hsplit]
  calc
    _ ≤ ‖(F - G) * P * F‖ + ‖G * P * (F - G)‖ := norm_add_le _ _
    _ ≤ (ε * 1) * bound + ((bound + ε) * 1) * ε := by
      have hleft : ‖(F - G) * P‖ ≤ ε * 1 :=
        (norm_mul_le _ _).trans (mul_le_mul hFG hP (norm_nonneg _) hε)
      have hright : ‖G * P‖ ≤ (bound + ε) * 1 :=
        (norm_mul_le _ _).trans (mul_le_mul hG hP (norm_nonneg _) (add_nonneg hb hε))
      exact add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul hleft hF (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans (mul_le_mul hright hFG (norm_nonneg _) (by positivity)))
    _ = _ := by ring

end Qatlib.Papers.MatrixFunc24.MainResults
