/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Resolvent bounds from a field-of-values gap

The real part of the Euclidean quadratic form supplies a uniform spectral-norm bound
for the imaginary shifts in [WangLiu2026SignEmbedding], Lemma 5.5, and for the normalized
positive shifts in Lemma 8.11 ([arXiv v2](https://arxiv.org/abs/2604.25333v2)).
These bounds concern matrix inverses and conditioning. They take no oracle or block-encoding inputs.
-/

@[expose] public section

namespace Qatlib.Papers.SignEmbed26.SignCore

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A field-of-values lower bound in the Euclidean inner product. -/
def FieldOfValuesGap (A : Matrix n n ℂ) (μ : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℂ n, μ * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanCLM (𝕜 := ℂ) (n := n) A x⟫_ℂ).re

/-- A positive lower bound on every Euclidean norm expansion gives invertibility and an
upper bound on the spectral norm of the inverse. -/
private theorem inverse_bound_of_lower_norm (A : Matrix n n ℂ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x : EuclideanSpace ℂ n, c * ‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (n := n) A x‖) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ c⁻¹ := by
  have hinj : Function.Injective (toEuclideanCLM (𝕜 := ℂ) (n := n) A) := by
    intro x y hxy
    have hx : toEuclideanCLM (𝕜 := ℂ) (n := n) A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hb := h (x - y)
    rw [hx, norm_zero] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hb hc) (norm_nonneg _)))
  have hu : IsUnit A := mulVec_injective_iff_isUnit.mp fun x y hxy => by
    have he : toEuclideanCLM (𝕜 := ℂ) (n := n) A (WithLp.toLp 2 x) =
        toEuclideanCLM (𝕜 := ℂ) (n := n) A (WithLp.toLp 2 y) := by
      simp only [toEuclideanCLM_toLp, hxy]
    exact congrArg WithLp.ofLp (hinj he)
  refine ⟨hu, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun x => ?_
  have hmul : toEuclideanCLM (𝕜 := ℂ) (n := n) A (toEuclideanCLM (𝕜 := ℂ) (n := n) A⁻¹ x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hu), map_one]
    rfl
  have hb := h (toEuclideanCLM (𝕜 := ℂ) (n := n) A⁻¹ x)
  rw [hmul] at hb
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hb)

/-- A coercive quadratic form bounds the Euclidean norm expansion by the same constant. -/
private theorem lower_norm_of_field_of_values {A : Matrix n n ℂ} {μ : ℝ}
    (h : FieldOfValuesGap A μ) (x : EuclideanSpace ℂ n) :
    μ * ‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (n := n) A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hc := (h x).trans (re_inner_le_norm (𝕜 := ℂ) x (toEuclideanCLM (𝕜 := ℂ) (n := n) A x))
  exact le_of_mul_le_mul_left (by simpa [pow_two, mul_left_comm, mul_assoc] using hc)
    (norm_pos_iff.mpr hx)

/-- A complex scalar shift raises the field-of-values lower bound by its real part. -/
private theorem field_of_values_gap_add_scalar {A : Matrix n n ℂ} {μ : ℝ}
    (h : FieldOfValuesGap A μ) (z : ℂ) :
    FieldOfValuesGap (A + z • (1 : Matrix n n ℂ)) (μ + z.re) := by
  intro x
  have hx : toEuclideanCLM (𝕜 := ℂ) (n := n) (A + z • (1 : Matrix n n ℂ)) x =
      toEuclideanCLM (𝕜 := ℂ) (n := n) A x + z • x := by simp
  rw [hx, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, add_mul]
  exact add_le_add (h x) le_rfl

/-- For a positive field-of-values gap, the entire imaginary-shift family is invertible
with spectral inverse norm at most `1 / μ`. Outside the disk of radius `‖A‖`, the
reverse triangle inequality gives the second resolvent bound of Lemma 5.5. -/
theorem imaginary_shift_resolvent_bound (A : Matrix n n ℂ) {μ : ℝ}
    (hμ : 0 < μ) (hA : FieldOfValuesGap A μ) :
    ∀ t : ℝ, let T := A + ((t : ℂ) * Complex.I) • (1 : Matrix n n ℂ)
      IsUnit T ∧ ‖T⁻¹‖ ≤ μ⁻¹ ∧ (‖A‖ < |t| → ‖T⁻¹‖ ≤ (|t| - ‖A‖)⁻¹) := by
  intro t
  let z : ℂ := (t : ℂ) * Complex.I
  let T := A + z • (1 : Matrix n n ℂ)
  have hgap : FieldOfValuesGap T μ := by
    simpa [T, z, Complex.mul_re] using field_of_values_gap_add_scalar hA z
  obtain ⟨hu, hb⟩ := inverse_bound_of_lower_norm T hμ
    (lower_norm_of_field_of_values hgap)
  refine ⟨hu, hb, fun ht => ?_⟩
  refine (inverse_bound_of_lower_norm T (sub_pos.mpr ht) fun x => ?_).2
  have hx : toEuclideanCLM (𝕜 := ℂ) (n := n) T x = toEuclideanCLM (𝕜 := ℂ) (n := n) A x + z • x := by simp [T]
  have hz : ‖z • x‖ = |t| * ‖x‖ := by
    simp [z, norm_smul, Real.norm_eq_abs]
  have htri : ‖z • x‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (n := n) T x‖ + ‖toEuclideanCLM (𝕜 := ℂ) (n := n) A x‖ := by
    have he : z • x = toEuclideanCLM (𝕜 := ℂ) (n := n) T x - toEuclideanCLM (𝕜 := ℂ) (n := n) A x := by rw [hx]; abel
    calc
      ‖z • x‖ = ‖toEuclideanCLM (𝕜 := ℂ) (n := n) T x - toEuclideanCLM (𝕜 := ℂ) (n := n) A x‖ := congrArg norm he
      _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (n := n) T x‖ + ‖toEuclideanCLM (𝕜 := ℂ) (n := n) A x‖ := norm_sub_le _ _
  have hop := (toEuclideanCLM (𝕜 := ℂ) (n := n) A).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at hop
  rw [hz] at htri
  rw [sub_mul]
  linarith

/-- A unit spectral-norm input with positive field-of-values gap has contractive normalized
positive shifts. The inverse profile is bounded by the same constant `1 / μ` for every
real shift parameter, with the profile attaining this constant at zero. -/
theorem positive_shift_profile_bound (A : Matrix n n ℂ) {μ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hA : FieldOfValuesGap A μ) (hAn : ‖A‖ ≤ 1) :
    ∀ t : ℝ, let T := A + ((t : ℂ) ^ 2) • (1 : Matrix n n ℂ)
      IsUnit T ∧ ‖(((1 + t ^ 2 : ℝ)⁻¹) : ℂ) • T‖ ≤ 1 ∧
      (1 + t ^ 2) * ‖T⁻¹‖ ≤ (1 + t ^ 2) / (μ + t ^ 2) ∧
      (1 + t ^ 2) / (μ + t ^ 2) ≤ μ⁻¹ := by
  intro t
  let T := A + ((t : ℂ) ^ 2) • (1 : Matrix n n ℂ)
  have hpos : 0 < μ + t ^ 2 := by positivity
  have hone : 0 < 1 + t ^ 2 := by positivity
  have hgap : FieldOfValuesGap T (μ + t ^ 2) := by
    have hs := field_of_values_gap_add_scalar hA ((t : ℂ) ^ 2)
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_pow] at hs
    exact hs
  obtain ⟨hu, hb⟩ := inverse_bound_of_lower_norm T hpos
    (lower_norm_of_field_of_values hgap)
  refine ⟨hu, ?_, ?_, ?_⟩
  · have hn1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      rw [← l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.norm_id_le
    have hnt : ‖T‖ ≤ 1 + t ^ 2 := by
      calc
        ‖T‖ ≤ ‖A‖ + ‖((t : ℂ) ^ 2) • (1 : Matrix n n ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + t ^ 2 := by
          rw [norm_smul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg t)]
          simpa using add_le_add hAn (mul_le_mul_of_nonneg_left hn1 (sq_nonneg t))
    have hcoef : ‖(((1 + t ^ 2 : ℝ)⁻¹) : ℂ)‖ = (1 + t ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hone]
    calc
      ‖(((1 + t ^ 2 : ℝ)⁻¹) : ℂ) • T‖ = ‖T‖ / (1 + t ^ 2) := by
        rw [norm_smul, hcoef, div_eq_inv_mul]
      _ ≤ 1 := (div_le_one hone).mpr hnt
  · exact (mul_le_mul_of_nonneg_left hb hone.le).trans_eq (div_eq_mul_inv _ _).symm
  · rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ hμ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hμ1) (sq_nonneg t)]

end Qatlib.Papers.SignEmbed26.SignCore
