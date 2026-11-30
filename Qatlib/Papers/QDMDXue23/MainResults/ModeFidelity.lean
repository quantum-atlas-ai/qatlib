/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Phase alignment and mode fidelity

For unit vectors in a complex inner product space, phase alignment gives an exact relation
between the squared Euclidean distance and the absolute overlap. This gives a uniform estimate
from the identity in the proof of Lemma 6 and a distance-to-overlap bound for Theorem 2 of
[QDMDXue23] ([DOI](https://doi.org/10.34133/icomputing.0045)). The estimates apply after the
vectors have been normalized and do not model how the algorithm prepares them.
-/

public section

namespace Qatlib.Papers.QDMDXue23

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A phase determined by the inner product attains squared distance twice the absolute
overlap deficit for two unit vectors. -/
theorem exists_phase_norm_sub_sq_eq (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ θ : ℝ, ‖x - Complex.exp (θ * Complex.I) • y‖ ^ 2 = 2 * (1 - ‖⟪x, y⟫_ℂ‖) := by
  refine ⟨-Complex.arg ⟪x, y⟫_ℂ, ?_⟩
  have hphase (z : ℂ) : Complex.exp ((↑(-z.arg) : ℂ) * Complex.I) * z = ↑‖z‖ := by
    calc
      _ = Complex.exp ((↑(-z.arg) : ℂ) * Complex.I) *
          (↑‖z‖ * Complex.exp (↑z.arg * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
      _ = ↑‖z‖ * (Complex.exp ((↑(-z.arg) : ℂ) * Complex.I) *
          Complex.exp (↑z.arg * Complex.I)) := by ring
      _ = ↑‖z‖ := by rw [← Complex.exp_add]; simp [neg_mul]
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hphase, norm_smul,
    Complex.norm_exp_ofReal_mul_I, hx, hy]
  change 1 ^ 2 - 2 * (↑‖⟪x, y⟫_ℂ‖ : ℂ).re + (1 * 1) ^ 2 = 2 * (1 - ‖⟪x, y⟫_ℂ‖)
  rw [Complex.ofReal_re]
  ring

/-- A squared overlap of at least `1 - ε` gives an aligned Euclidean distance at most
`√(2ε)`, with the same constant for every pair of unit vectors. -/
theorem exists_phase_norm_sub_le_of_sq_overlap (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {ε : ℝ} (h : 1 - ε ≤ ‖⟪x, y⟫_ℂ‖ ^ 2) :
    ∃ θ : ℝ, ‖x - Complex.exp (θ * Complex.I) • y‖ ≤ Real.sqrt (2 * ε) := by
  have hunit : ‖⟪x, y⟫_ℂ‖ ≤ 1 := by simpa [hx, hy] using norm_inner_le_norm (𝕜 := ℂ) x y
  have hsq : ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ ‖⟪x, y⟫_ℂ‖ := by
    nlinarith [mul_nonneg (norm_nonneg ⟪x, y⟫_ℂ) (sub_nonneg.mpr hunit)]
  obtain ⟨θ, hθ⟩ := exists_phase_norm_sub_sq_eq x y hx hy
  exact ⟨θ, Real.le_sqrt_of_sq_le (by linarith)⟩

/-- A squared distance budget of `2ε` after any phase alignment guarantees absolute
overlap at least `1 - ε` for unit vectors. -/
theorem overlap_ge_one_sub_of_phase_norm_sub_sq_le (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {ε θ : ℝ} (h : ‖x - Complex.exp (θ * Complex.I) • y‖ ^ 2 ≤ 2 * ε) :
    1 - ε ≤ ‖⟪x, y⟫_ℂ‖ := by
  have hre := Complex.re_le_norm (Complex.exp (θ * Complex.I) * ⟪x, y⟫_ℂ)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at hre
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul,
    Complex.norm_exp_ofReal_mul_I, hx, hy] at h
  change 1 ^ 2 - 2 * (Complex.exp (θ * Complex.I) * ⟪x, y⟫_ℂ).re + (1 * 1) ^ 2 ≤
    2 * ε at h
  linarith

end Qatlib.Papers.QDMDXue23
